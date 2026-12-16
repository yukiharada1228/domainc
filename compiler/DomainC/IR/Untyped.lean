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
  | call (name : String) (param : Ty) (body arg : UExpr)
  deriving Repr, Inhabited, BEq

def BinOp.name {a b c : Ty} : BinOp a b c → String
  | .natAdd => "nat.add" | .natSub => "nat.sub" | .natMul => "nat.mul"
  | .natEq => "nat.eq" | .natLt => "nat.lt" | .natLe => "nat.le"
  | .intAdd => "int.add" | .intSub => "int.sub" | .intMul => "int.mul"
  | .intEq => "int.eq" | .intLt => "int.lt" | .intLe => "int.le"
  | .and => "bool.and" | .or => "bool.or" | .boolEq => "bool.eq"

def UnOp.name {a b : Ty} : UnOp a b → String
  | .not => "bool.not" | .intNeg => "int.neg" | .natToInt => "nat.toInt"

def binOps : List ((a : Ty) × (b : Ty) × (c : Ty) × BinOp a b c) :=
  [⟨_, _, _, .natAdd⟩, ⟨_, _, _, .natSub⟩, ⟨_, _, _, .natMul⟩, ⟨_, _, _, .natEq⟩,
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

def expect {Γ : Ctx} (want : Ty) (what : String) : TExpr Γ → Except String (Expr Γ want)
  | ⟨got, e⟩ => if h : got = want then pure (h ▸ e)
    else throw s!"type mismatch in {what}: expected {repr want}, got {repr got}"

def expectProd {Γ : Ctx} (what : String) :
    TExpr Γ → Except String ((a : Ty) × (b : Ty) × Expr Γ (.prod a b))
  | ⟨.prod a b, e⟩ => pure ⟨a, b, e⟩
  | ⟨t, _⟩ => throw s!"{what}: expected a product, got {repr t}"

/-- Type check an untyped expression in context `Γ`. -/
def check (Γ : Ctx) : UExpr → Except String (TExpr Γ)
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
    let ⟨ta, ea⟩ ← check Γ a
    match ta with
    | .enum n cs => do
      let eb ← expect (.enum n cs) "enumEq" (← check Γ b)
      pure ⟨_, .enumEq ea eb⟩
    | t => throw s!"enumEq: {repr t} is not an enum type"
  | .let_ e body => do
    let ⟨σ, ee⟩ ← check Γ e
    let ⟨τ, eb⟩ ← check (σ :: Γ) body
    pure ⟨τ, .let_ ee eb⟩
  | .ite c t f => do
    let ec ← expect .bool "if condition" (← check Γ c)
    let ⟨τ, et⟩ ← check Γ t
    let ef ← expect τ "else branch" (← check Γ f)
    pure ⟨τ, .ite ec et ef⟩
  | .bin op a b => do
    let some ⟨ta, tb, tc, o⟩ := binOps.find? (fun x => x.2.2.2.name == op)
      | throw s!"unsupported binary operator '{op}'"
    let ea ← expect ta op (← check Γ a)
    let eb ← expect tb op (← check Γ b)
    pure ⟨tc, .bin o ea eb⟩
  | .un op a => do
    let some ⟨ta, tb, o⟩ := unOps.find? (fun x => x.2.2.name == op)
      | throw s!"unsupported unary operator '{op}'"
    let ea ← expect ta op (← check Γ a)
    pure ⟨tb, .un o ea⟩
  | .pair a b => do
    let ⟨ta, ea⟩ ← check Γ a
    let ⟨tb, eb⟩ ← check Γ b
    pure ⟨.prod ta tb, .pair ea eb⟩
  | .fst p => do
    let ⟨a, _, e⟩ ← expectProd "fst" (← check Γ p)
    pure ⟨a, .fst e⟩
  | .snd p => do
    let ⟨_, b, e⟩ ← expectProd "snd" (← check Γ p)
    pure ⟨b, .snd e⟩
  | .inl b x => do
    let ⟨a, e⟩ ← check Γ x
    pure ⟨.sum a b, .inl b e⟩
  | .inr a x => do
    let ⟨b, e⟩ ← check Γ x
    pure ⟨.sum a b, .inr a e⟩
  | .caseSum s l r => do
    let ⟨ts, es⟩ ← check Γ s
    match ts with
    | .sum a b => do
      let ⟨τ, el⟩ ← check (a :: Γ) l
      let er ← expect τ "caseSum right branch" (← check (b :: Γ) r)
      pure ⟨τ, .caseSum es el er⟩
    | t => throw s!"caseSum: {repr t} is not a sum type"
  | .none a => pure ⟨.option a, .none a⟩
  | .some x => do
    let ⟨a, e⟩ ← check Γ x
    pure ⟨.option a, .some e⟩
  | .caseOption o n s => do
    let ⟨to, eo⟩ ← check Γ o
    match to with
    | .option a => do
      let ⟨τ, en⟩ ← check Γ n
      let es ← expect τ "caseOption some branch" (← check (a :: Γ) s)
      pure ⟨τ, .caseOption eo en es⟩
    | t => throw s!"caseOption: {repr t} is not an option type"
  | .ok e x => do
    let ⟨a, ex⟩ ← check Γ x
    pure ⟨.result e a, .ok e ex⟩
  | .err a x => do
    let ⟨e, ex⟩ ← check Γ x
    pure ⟨.result e a, .err a ex⟩
  | .caseResult r e a => do
    let ⟨tr, er⟩ ← check Γ r
    match tr with
    | .result te ta => do
      let ⟨τ, ee⟩ ← check (te :: Γ) e
      let ea ← expect τ "caseResult ok branch" (← check (ta :: Γ) a)
      pure ⟨τ, .caseResult er ee ea⟩
    | t => throw s!"caseResult: {repr t} is not a result type"
  | .call name param body arg => do
    let ⟨ρ, eb⟩ ← check [param] body
    let ea ← expect param s!"argument of {name}" (← check Γ arg)
    pure ⟨ρ, .call name eb ea⟩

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
  | @Expr.call _ σ _ name body arg => .call name σ body.erase arg.erase

end DomainC.IR
