import DomainC.IR.Expr
/-!
# Untyped IR, type checker and erasure

`UExpr` is the serialisable form. Loading always re-type-checks into the
intrinsically typed `Expr`, so an ill-typed IR can never be evaluated or
emitted (plan §6: "読み込み時に再型検査する").
-/
namespace DomainC.IR

inductive UExpr where
  | var (i : Nat)
  | litBool (b : Bool) | litNat (n : Nat) | litInt (i : Int) | unit
  | enumLit (t : Ty) (i : Nat)
  | enumEq (a b : UExpr)
  | let_ (e body : UExpr)
  | ite (c t f : UExpr)
  | bin (op : String) (a b : UExpr)
  | un (op : String) (a : UExpr)
  | pair (a b : UExpr) | fst (p : UExpr) | snd (p : UExpr)
  | inl (b : Ty) (x : UExpr) | inr (a : Ty) (x : UExpr)
  | caseSum (s l r : UExpr)
  | none (a : Ty) | some (x : UExpr)
  | caseOption (o n s : UExpr)
  | ok (e : Ty) (x : UExpr) | err (a : Ty) (x : UExpr)
  | caseResult (r e a : UExpr)
  | nil (a : Ty)
  | cons (x xs : UExpr)
  | foldl (step init xs : UExpr)
  | wrap (t : Ty) (x : UExpr)
  | unwrap (x : UExpr)
  /-- Call of a previously defined function, by stable id (no embedded body:
  a module is a table of definitions, so size stays linear, #50). -/
  | callRef (name : String) (arg : UExpr)
  deriving Repr, Inhabited, BEq

def BinOp.name {a b c : Ty} : BinOp a b c → String
  | .natAdd => "nat.add" | .natSub => "nat.sub" | .natMul => "nat.mul"
  | .natDiv => "nat.div" | .natMod => "nat.mod"
  | .natEq => "nat.eq" | .natLt => "nat.lt" | .natLe => "nat.le"
  | .intAdd => "int.add" | .intSub => "int.sub" | .intMul => "int.mul"
  | .intEq => "int.eq" | .intLt => "int.lt" | .intLe => "int.le"
  | .and => "bool.and" | .or => "bool.or" | .boolEq => "bool.eq"

def UnOp.name {a b : Ty} : UnOp a b → String
  | .not => "bool.not" | .intNeg => "int.neg" | .natToInt => "nat.toInt"

def binOps : List ((a : Ty) × (b : Ty) × (c : Ty) × BinOp a b c) :=
  [⟨_, _, _, .natAdd⟩, ⟨_, _, _, .natSub⟩, ⟨_, _, _, .natMul⟩, ⟨_, _, _, .natDiv⟩, ⟨_, _, _, .natMod⟩, ⟨_, _, _, .natEq⟩,
   ⟨_, _, _, .natLt⟩, ⟨_, _, _, .natLe⟩, ⟨_, _, _, .intAdd⟩, ⟨_, _, _, .intSub⟩,
   ⟨_, _, _, .intMul⟩, ⟨_, _, _, .intEq⟩, ⟨_, _, _, .intLt⟩, ⟨_, _, _, .intLe⟩,
   ⟨_, _, _, .and⟩, ⟨_, _, _, .or⟩, ⟨_, _, _, .boolEq⟩]

def unOps : List ((a : Ty) × (b : Ty) × UnOp a b) :=
  [⟨_, _, .not⟩, ⟨_, _, .intNeg⟩, ⟨_, _, .natToInt⟩]

def Var.toNat {Γ : Ctx} {τ : Ty} : Var Γ τ → Nat
  | .here => 0
  | .there x => x.toNat + 1

def lookupVar : (Γ : Ctx) → Nat → Option ((τ : Ty) × Var Γ τ)
  | [], _ => Option.none
  | τ :: _, 0 => Option.some ⟨τ, .here⟩
  | _ :: Γ, n + 1 => (lookupVar Γ n).map fun ⟨τ, x⟩ => ⟨τ, .there x⟩

abbrev TExpr (Γ : Ctx) := (τ : Ty) × Expr Γ τ

/-- A serialised definition: a closed unary function with a stable id. -/
structure UDef where
  id : String
  param : Ty
  result : Ty
  body : UExpr
  /-- Exported entry point (helpers are emitted but not exported). -/
  export_ : Bool := true
  /-- Lean parameter names, one per component of `param` (`[]` for a
  constant). Printing only (API façade, #84); unknown (`none`) when the
  definition did not come from lowering. -/
  paramNames : Option (List String) := none

/-- A type-checked definition. -/
structure Def where
  id : String
  param : Ty
  result : Ty
  body : Expr [param] result
  export_ : Bool := true
  paramNames : Option (List String) := none

def expect {Γ : Ctx} (want : Ty) (what : String) : TExpr Γ → Except String (Expr Γ want)
  | ⟨got, e⟩ => if h : got = want then pure (h ▸ e)
    else throw s!"type mismatch in {what}: expected {repr want}, got {repr got}"

def expectProd {Γ : Ctx} (what : String) :
    TExpr Γ → Except String ((a : Ty) × (b : Ty) × Expr Γ (.prod a b))
  | ⟨.prod a b, e⟩ => pure ⟨a, b, e⟩
  | ⟨t, _⟩ => throw s!"{what}: expected a product, got {repr t}"

/-- Type check an untyped expression in context `Γ`; `callRef`s resolve to the
already type-checked definitions in `fns` (no re-checking of bodies). -/
def checkIn (fns : List Def) (Γ : Ctx) : UExpr → Except String (TExpr Γ)
  | .var i => match lookupVar Γ i with
    | Option.some ⟨τ, x⟩ => pure ⟨τ, .var x⟩
    | Option.none => throw s!"unbound variable #{i}"
  | .litBool b => pure ⟨_, .litBool b⟩
  | .litNat n => pure ⟨_, .litNat n⟩
  | .litInt i => pure ⟨_, .litInt i⟩
  | .unit => pure ⟨_, .unit⟩
  | .enumLit t i => match t with
    | .enum n cs => if h : i < cs.length then pure ⟨.enum n cs, .enumLit ⟨i, h⟩⟩
      else throw s!"enum index {i} out of range for {n}"
    | t => throw s!"enumLit: {repr t} is not an enum type"
  | .enumEq a b => do
    let ⟨ta, ea⟩ ← checkIn fns Γ a
    match ta with
    | .enum n cs => do
      let eb ← expect (.enum n cs) "enumEq" (← checkIn fns Γ b)
      pure ⟨_, .enumEq ea eb⟩
    | t => throw s!"enumEq: {repr t} is not an enum type"
  | .let_ e body => do
    let ⟨σ, ee⟩ ← checkIn fns Γ e
    let ⟨τ, eb⟩ ← checkIn fns (σ :: Γ) body
    pure ⟨τ, .let_ ee eb⟩
  | .ite c t f => do
    let ec ← expect .bool "if condition" (← checkIn fns Γ c)
    let ⟨τ, et⟩ ← checkIn fns Γ t
    let ef ← expect τ "else branch" (← checkIn fns Γ f)
    pure ⟨τ, .ite ec et ef⟩
  | .bin op a b => do
    let some ⟨ta, tb, tc, o⟩ := binOps.find? (fun x => x.2.2.2.name == op)
      | throw s!"unsupported binary operator '{op}'"
    let ea ← expect ta op (← checkIn fns Γ a)
    let eb ← expect tb op (← checkIn fns Γ b)
    pure ⟨tc, .bin o ea eb⟩
  | .un op a => do
    let some ⟨ta, tb, o⟩ := unOps.find? (fun x => x.2.2.name == op)
      | throw s!"unsupported unary operator '{op}'"
    let ea ← expect ta op (← checkIn fns Γ a)
    pure ⟨tb, .un o ea⟩
  | .pair a b => do
    let ⟨ta, ea⟩ ← checkIn fns Γ a
    let ⟨tb, eb⟩ ← checkIn fns Γ b
    pure ⟨.prod ta tb, .pair ea eb⟩
  | .fst p => do
    let ⟨a, _, e⟩ ← expectProd "fst" (← checkIn fns Γ p)
    pure ⟨a, .fst e⟩
  | .snd p => do
    let ⟨_, b, e⟩ ← expectProd "snd" (← checkIn fns Γ p)
    pure ⟨b, .snd e⟩
  | .inl b x => do
    let ⟨a, e⟩ ← checkIn fns Γ x
    pure ⟨.sum a b, .inl b e⟩
  | .inr a x => do
    let ⟨b, e⟩ ← checkIn fns Γ x
    pure ⟨.sum a b, .inr a e⟩
  | .caseSum s l r => do
    let ⟨ts, es⟩ ← checkIn fns Γ s
    match ts with
    | .sum a b => do
      let ⟨τ, el⟩ ← checkIn fns (a :: Γ) l
      let er ← expect τ "caseSum right branch" (← checkIn fns (b :: Γ) r)
      pure ⟨τ, .caseSum es el er⟩
    | t => throw s!"caseSum: {repr t} is not a sum type"
  | .none a => pure ⟨.option a, .none a⟩
  | .some x => do
    let ⟨a, e⟩ ← checkIn fns Γ x
    pure ⟨.option a, .some e⟩
  | .caseOption o n s => do
    let ⟨to, eo⟩ ← checkIn fns Γ o
    match to with
    | .option a => do
      let ⟨τ, en⟩ ← checkIn fns Γ n
      let es ← expect τ "caseOption some branch" (← checkIn fns (a :: Γ) s)
      pure ⟨τ, .caseOption eo en es⟩
    | t => throw s!"caseOption: {repr t} is not an option type"
  | .ok e x => do
    let ⟨a, ex⟩ ← checkIn fns Γ x
    pure ⟨.result e a, .ok e ex⟩
  | .err a x => do
    let ⟨e, ex⟩ ← checkIn fns Γ x
    pure ⟨.result e a, .err a ex⟩
  | .caseResult r e a => do
    let ⟨tr, er⟩ ← checkIn fns Γ r
    match tr with
    | .result te ta => do
      let ⟨τ, ee⟩ ← checkIn fns (te :: Γ) e
      let ea ← expect τ "caseResult ok branch" (← checkIn fns (ta :: Γ) a)
      pure ⟨τ, .caseResult er ee ea⟩
    | t => throw s!"caseResult: {repr t} is not a result type"
  | .nil a => pure ⟨.list a, .nil a⟩
  | .cons x xs => do
    let ⟨a, ex⟩ ← checkIn fns Γ x
    let exs ← expect (.list a) "cons tail" (← checkIn fns Γ xs)
    pure ⟨.list a, .cons ex exs⟩
  | .foldl step init xs => do
    let ⟨txs, exs⟩ ← checkIn fns Γ xs
    match txs with
    | .list a => do
      let ⟨b, ei⟩ ← checkIn fns Γ init
      let es ← expect b "foldl step" (← checkIn fns (a :: b :: Γ) step)
      pure ⟨b, .foldl es ei exs⟩
    | t => throw s!"foldl: {repr t} is not a list type"
  | .wrap t x => do
    match t with
    | .named n fs inner => do
      let ex ← expect inner s!"record {n}" (← checkIn fns Γ x)
      pure ⟨.named n fs inner, .wrap ex⟩
    | t => throw s!"wrap: {repr t} is not a record type"
  | .unwrap x => do
    let ⟨tx, ex⟩ ← checkIn fns Γ x
    match tx, ex with
    | .named _ _ inner, ex => pure ⟨inner, .unwrap ex⟩
    | t, _ => throw s!"unwrap: {repr t} is not a record type"
  | .callRef name arg => do
    let some d := fns.find? (·.id == name) | throw s!"call of unknown function '{name}'"
    let ea ← expect d.param s!"argument of {name}" (← checkIn fns Γ arg)
    pure ⟨d.result, .call name d.body ea⟩

def check (Γ : Ctx) (u : UExpr) : Except String (TExpr Γ) := checkIn [] Γ u

/-- Erase a typed expression to its serialisable form. -/
def Expr.erase {Γ : Ctx} {τ : Ty} : Expr Γ τ → UExpr
  | .var x => .var x.toNat
  | .litBool b => .litBool b
  | .litNat n => .litNat n
  | .litInt i => .litInt i
  | .unit => .unit
  | @Expr.enumLit _ n cs i => .enumLit (.enum n cs) i.val
  | .enumEq a b => .enumEq a.erase b.erase
  | .let_ e b => .let_ e.erase b.erase
  | .ite c t f => .ite c.erase t.erase f.erase
  | .bin op a b => .bin op.name a.erase b.erase
  | .un op a => .un op.name a.erase
  | .pair a b => .pair a.erase b.erase
  | .fst p => .fst p.erase
  | .snd p => .snd p.erase
  | .inl b x => .inl b x.erase
  | .inr a x => .inr a x.erase
  | .caseSum s l r => .caseSum s.erase l.erase r.erase
  | .none a => .none a
  | .some x => .some x.erase
  | .caseOption o n s => .caseOption o.erase n.erase s.erase
  | .ok e x => .ok e x.erase
  | .err a x => .err a x.erase
  | .caseResult r e a => .caseResult r.erase e.erase a.erase
  | .nil a => .nil a
  | .cons x xs => .cons x.erase xs.erase
  | .foldl step init xs => .foldl step.erase init.erase xs.erase
  | @Expr.wrap _ n fs t x => .wrap (.named n fs t) x.erase
  | .unwrap x => .unwrap x.erase
  | .call name _ arg => .callRef name arg.erase

end DomainC.IR
