import Lean
import DomainC.IR.Json
/-!
# Frontend: allow-list lowering of elaborated Lean definitions to IR (D08)

Only explicitly requested declarations are processed. Lowering works on the
elaborated, kernel-checked declarations and accepts a fixed set of shapes:

* types: `Bool Unit Nat Int Prod Sum Option Except`, parameter-free enums
  (all constructors nullary) and parameter-free structures (lowered to
  right-nested products);
* terms: literals, `let`/`have`, `if`/`cond`, `decide`, the arithmetic and
  comparison operators listed in `binTable` **with their standard instances
  only**, constructors/projections of the types above, and calls to other
  user definitions (non-recursive, all arguments explicit, fully applied).

Everything else is rejected with a diagnostic naming the declaration and its
source position. In particular: recursion, `match` (not yet supported),
lambdas/higher-order values, implicit or instance arguments, universe
polymorphism, IO and any non-allow-listed constant or instance.

For `decide p` / `if p then …` any `Decidable p` instance is accepted:
`Decidable p` is a subsingleton, so the Boolean is determined by `p` alone.
-/
namespace DomainC.Frontend
open Lean Meta DomainC.IR

structure Diag where
  decl : Name
  message : String
  module : Option Name := none
  line : Option Nat := none
  column : Option Nat := none

def Diag.render (d : Diag) : String :=
  let pos := match d.line, d.column with
    | some l, some c => s!"{(d.module.map toString).getD "<input>"}:{l}:{c}: "
    | _, _ => ""
  s!"{pos}in {d.decl}: {d.message}"

structure LCtx where
  decl : Name
  stack : List Name := []
  /-- IR binders introduced inside the body (let/case), innermost first. -/
  binders : List FVarId := []
  /-- Lean parameters, mapped to a projection path on the single IR parameter
  (`false` = fst, `true` = snd). -/
  params : List (FVarId × List Bool) := []

/-- Lean-level signature of a lowered definition (for translation
validation, D17): parameter types and result type as Lean source text. -/
structure LeanSig where
  id : String
  decl : Name
  params : List String
  result : String
  deriving Inhabited

/-- Lowered definitions so far, in dependency order (callees first). -/
structure LState where
  defs : Array UDef := #[]
  sigs : Array LeanSig := #[]

abbrev LowerM := ReaderT LCtx (StateT LState (ExceptT Diag MetaM))

def isCoreModule (m : Name) : Bool := [`Init, `Std, `Lean].any (·.isPrefixOf m)

def declModule? (n : Name) : MetaM (Option Name) := do
  let env ← getEnv
  return (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?

def fail {α : Type} (msg : String) : LowerM α := do
  let d := (← read).decl
  let mod ← declModule? d
  let rng ← findDeclarationRanges? d
  let diag : Diag := { decl := d, message := msg, module := mod, line := rng.map (·.range.pos.line), column := rng.map (·.range.pos.column) }
  throwThe Diag diag

def showE (e : Expr) : LowerM String := do
  return toString (← ppExpr e)

/-! ## Types -/

/-- Render an (allow-listed) Lean type as source text with full names. -/
partial def renderType (t : Expr) : LowerM String := do
  let t := t.consumeMData
  match t.getAppFn, t.getAppArgs with
  | .const n _, #[] => return "@" ++ n.toString
  | .const n _, args => return "(@" ++ n.toString ++ " " ++ " ".intercalate (← args.toList.mapM renderType) ++ ")"
  | _, _ => fail s!"cannot render type {← showE t}"

def enumCtors? (n : Name) : MetaM (Option (List Name)) := do
  let some (.inductInfo iv) := (← getEnv).find? n | return none
  if iv.numParams != 0 || iv.numIndices != 0 || iv.isRec || !iv.levelParams.isEmpty then return none
  for c in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? c | return none
    if cv.numFields != 0 then return none
  return some iv.ctors

def structFields? (n : Name) : MetaM (Option (Name × List (Name × Expr))) := do
  let env ← getEnv
  unless isStructure env n do return none
  if isClass env n then return none
  let some (.inductInfo iv) := env.find? n | return none
  if iv.numParams != 0 || !iv.levelParams.isEmpty || iv.isRec then return none
  let ctor := getStructureCtor env n
  let fields := getStructureFields env n
  let tys ← forallTelescope ctor.type fun xs _ => xs.toList.mapM (fun x => inferType x)
  if tys.length != fields.size then return none
  return some (ctor.name, fields.toList.zip tys)

def nestProd : List Ty → Ty
  | [] => .unit
  | [t] => t
  | t :: ts => .prod t (nestProd ts)

/-- Right-nested sum of `n ≥ 1` alternatives. -/
def nestSum : List Ty → Ty
  | [] => .unit
  | [t] => t
  | t :: ts => .sum t (nestSum ts)

/-- A field name usable as an identifier (fallback `f<i>` for anonymous or
hygienic binder names). -/
def fieldName (n : Name) (i : Nat) : String :=
  let s := n.eraseMacroScopes.toString
  let ok := match s.toList with
    | c :: cs => (c.isAlpha || c == '_') && c.toNat < 128 && cs.all fun d => (d.isAlphanum || d == '_') && d.toNat < 128
    | [] => false
  if ok && !n.hasMacroScopes then s else s!"f{i}"

/-- Variants (#82): a non-recursive inductive without parameters or indices,
with at least two constructors and at least one constructor carrying data
(neither an enum nor a structure). Returns each constructor with its fields
(name, type); field types must not depend on earlier fields. -/
def variantCtors? (n : Name) : MetaM (Option (List (Name × List (String × Expr)))) := do
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | return none
  if iv.numParams != 0 || iv.numIndices != 0 || iv.isRec || !iv.levelParams.isEmpty then return none
  if iv.ctors.length < 2 || isStructure env n || isClass env n then return none
  let mut out := []
  let mut anyFields := false
  for c in iv.ctors do
    let some (.ctorInfo cv) := env.find? c | return none
    if cv.numFields > 0 then anyFields := true
    let fs? ← forallTelescope cv.type fun xs _ => do
      let mut fs := []
      for i in [0:xs.size] do
        let ty ← inferType xs[i]!
        if ty.hasFVar then return none
        fs := fs ++ [(fieldName (← xs[i]!.fvarId!.getDecl).userName i, ty)]
      return some fs
    let some fs := fs? | return none
    -- fallback names (`f<i>`) must not collide with real field names
    let fs := (List.range fs.length).zip fs |>.map fun (i, (nm, ty)) =>
      if (fs.filter (·.1 == nm)).length > 1 then (s!"{nm}_{i}", ty) else (nm, ty)
    out := out ++ [(c, fs)]
  return if anyFields then some out else none

/-- Path to component `i` of a right-nested product of `n` components. -/
def prodPath : Nat → Nat → List Bool
  | _, 0 => []
  | _, 1 => []
  | 0, _ => [false]
  | i + 1, n + 1 => true :: prodPath i n

def applyPath (e : UExpr) : List Bool → UExpr
  | [] => e
  | false :: p => applyPath (.fst e) p
  | true :: p => applyPath (.snd e) p

def nestPair : List UExpr → UExpr
  | [] => .unit
  | [x] => x
  | x :: xs => .pair x (nestPair xs)

partial def lowerTy (t : Expr) : LowerM Ty := do
  let t ← instantiateMVars t
  let t := t.consumeMData
  let fn := t.getAppFn
  let args := t.getAppArgs
  match fn.constName?, args.size with
  | some ``Bool, 0 => pure .bool
  | some ``Unit, 0 => pure .unit
  | some ``PUnit, 0 => pure .unit
  | some ``Nat, 0 => pure .nat
  | some ``Int, 0 => pure .int
  | some ``Prod, 2 => return .prod (← lowerTy args[0]!) (← lowerTy args[1]!)
  | some ``Sum, 2 => return .sum (← lowerTy args[0]!) (← lowerTy args[1]!)
  | some ``Option, 1 => return .option (← lowerTy args[0]!)
  | some ``Except, 2 => return .result (← lowerTy args[0]!) (← lowerTy args[1]!)
  | some ``List, 1 => return .list (← lowerTy args[0]!)
  | some n, 0 =>
    if let some cs ← enumCtors? n then
      return .enum n.toString (cs.map fun c => c.getString!)
    if let some (_, fs) ← structFields? n then
      return .named n.toString (fs.map fun (f, _) => f.toString) (nestProd (← fs.mapM fun (_, ty) => lowerTy ty))
    if let some cs ← variantCtors? n then
      let leaves ← cs.mapM fun (c, fs) => do
        return Ty.named c.toString (fs.map (·.1)) (nestProd (← fs.mapM fun (_, ty) => lowerTy ty))
      return .named n.toString (cs.map fun (c, _) => c.getString!) (nestSum leaves)
    fail s!"unsupported type {← showE t}"
  | _, _ => fail s!"unsupported type {← showE t}"

/-! ## Operators with their only accepted instances -/

def c0 (n : Name) : Expr := mkConst n
def instH (h : Name) (ty base : Name) : Expr := mkApp2 (mkConst h [levelZero]) (c0 ty) (c0 base)

/-- (function, type, expected instance, IR operator). -/
def binTable : List (Name × Name × Expr × String) := [
  (``HAdd.hAdd, ``Nat, instH ``instHAdd ``Nat ``instAddNat, "nat.add"),
  (``HSub.hSub, ``Nat, instH ``instHSub ``Nat ``instSubNat, "nat.sub"),
  (``HMul.hMul, ``Nat, instH ``instHMul ``Nat ``instMulNat, "nat.mul"),
  (``HDiv.hDiv, ``Nat, instH ``instHDiv ``Nat ``Nat.instDiv, "nat.div"),
  (``HMod.hMod, ``Nat, instH ``instHMod ``Nat ``Nat.instMod, "nat.mod"),
  (``HAdd.hAdd, ``Int, instH ``instHAdd ``Int ``Int.instAdd, "int.add"),
  (``HSub.hSub, ``Int, instH ``instHSub ``Int ``Int.instSub, "int.sub"),
  (``HMul.hMul, ``Int, instH ``instHMul ``Int ``Int.instMul, "int.mul")]

def relTable : List (Name × Name × Expr × String) := [
  (``LT.lt, ``Nat, c0 ``instLTNat, "nat.lt"), (``LE.le, ``Nat, c0 ``instLENat, "nat.le"),
  (``LT.lt, ``Int, c0 ``Int.instLTInt, "int.lt"), (``LE.le, ``Int, c0 ``Int.instLEInt, "int.le"),
  (``GT.gt, ``Nat, c0 ``instLTNat, "nat.lt"), (``GE.ge, ``Nat, c0 ``instLENat, "nat.le"),
  (``GT.gt, ``Int, c0 ``Int.instLTInt, "int.lt"), (``GE.ge, ``Int, c0 ``Int.instLEInt, "int.le")]

def isConstOf (e : Expr) (n : Name) : Bool := e.consumeMData.isConstOf n

/-- Inject a value of alternative `idx` into the right-nested sum `alts`. -/
def inject : List Ty → Nat → UExpr → UExpr
  | [], _, x => x
  | [_], _, x => x
  | _ :: rest, 0, x => .inl (nestSum rest) x
  | a :: rest, k + 1, x => .inr a (inject rest k x)

/-- Beta-reduce at the head until no head redex remains (an unfolded matcher
applies its alternatives, which are lambdas, to the constructor fields). -/
partial def betaHead (e : Expr) : Expr :=
  let e' := e.headBeta
  if e'.isHeadBetaTarget then betaHead e' else e'

/-- `if s = c₀ then b₀ else if s = c₁ then b₁ … else bₙ` with the scrutinee
bound at de Bruijn 0. -/
def enumChain (ty : Ty) : List (Nat × UExpr) → UExpr
  | [] => .unit
  | [(_, b)] => b
  | (i, b) :: rest => .ite (.enumEq (.var 0) (.enumLit ty i)) b (enumChain ty rest)

/-- `List α` as a Lean type. -/
def listTy (α : Expr) : Expr := mkApp (mkConst ``List [levelZero]) α

/-- Reverse a list: `foldl (fun acc x => x :: acc) [] xs` (#111). -/
def revList (ty : Ty) (xs : UExpr) : UExpr := .foldl (.cons (.var 0) (.var 1)) (.nil ty) xs

/-! ## Terms -/

mutual

partial def lowerVar (x : FVarId) : LowerM UExpr := do
  let ctx ← read
  match ctx.binders.idxOf? x with
  | some i => pure (.var i)
  | none =>
    match ctx.params.lookup x with
    | some path => pure (applyPath (.var ctx.binders.length) path)
    | none => fail s!"unknown local variable {← showE (.fvar x)}"

/-- Lower a decidable proposition to a Boolean IR expression. -/
partial def lowerProp (p : Expr) : LowerM UExpr := do
  let p := p.consumeMData
  let fn := p.getAppFn
  let args := p.getAppArgs
  match fn.constName?, args.size with
  | some ``Eq, 3 =>
    let ty ← lowerTy args[0]!
    if ty == .bool && isConstOf args[2]! ``Bool.true then return ← lower args[1]!
    let a ← lower args[1]!
    let b ← lower args[2]!
    match ty with
    | .nat => pure (.bin "nat.eq" a b)
    | .int => pure (.bin "int.eq" a b)
    | .bool => pure (.bin "bool.eq" a b)
    | .enum _ _ => pure (.enumEq a b)
    | t => fail s!"equality on {repr t} is not supported"
  | some ``Ne, 3 => return .un "bool.not" (← lowerProp (mkApp3 (mkConst ``Eq [levelOne]) args[0]! args[1]! args[2]!))
  | some ``Not, 1 => return .un "bool.not" (← lowerProp args[0]!)
  | some ``And, 2 => return .bin "bool.and" (← lowerProp args[0]!) (← lowerProp args[1]!)
  | some ``Or, 2 => return .bin "bool.or" (← lowerProp args[0]!) (← lowerProp args[1]!)
  | some r, 4 =>
    match relTable.find? (fun (f, ty, _, _) => f == r && isConstOf args[0]! ty) with
    | some (f, _, inst, op) =>
      unless args[1]! == inst do fail s!"non-standard instance in {← showE p}"
      let (a, b) := if f == ``GT.gt || f == ``GE.ge then (args[3]!, args[2]!) else (args[2]!, args[3]!)
      return .bin op (← lower a) (← lower b)
    | none => fail s!"unsupported proposition {← showE p}"
  | _, _ => fail s!"unsupported proposition {← showE p}"

partial def lowerCall (f : Name) (args : Array Expr) : LowerM UExpr := do
  let ctx ← read
  if ctx.stack.contains f then fail s!"recursion through '{f}' is not supported"
  unless (← get).defs.any (·.id == f.toString) do
    lowerDeclCore f false
  let argEs ← args.toList.mapM lower
  return .callRef f.toString (nestPair argEs)

partial def lower (e : Expr) : LowerM UExpr := do
  let e := e.consumeMData
  match e with
  | .fvar x => lowerVar x
  | .lit (.natVal n) => pure (.litNat n)
  | .letE n t v b _ => lowerLet n t v b
  | .proj s i x =>
    let some (_, fs) ← structFields? s | fail s!"projection of unsupported structure {s}"
    return applyPath (.unwrap (← lower x)) (prodPath i fs.length)
  | .lam .. => fail s!"lambdas / higher-order values are not supported: {← showE e}"
  | .forallE .. => fail s!"types as values are not supported: {← showE e}"
  | .sort .. => fail "sorts are not supported"
  | .mvar .. => fail "unassigned metavariable"
  | .bvar .. => fail "loose bound variable"
  | .lit (.strVal _) => fail "String is not supported"
  | .app .. | .const .. => lowerApp e
  | .mdata _ b => lower b

partial def lowerLet (n : Name) (t v b : Expr) : LowerM UExpr := do
  let _ ← lowerTy t
  let uv ← lower v
  withLocalDeclD n t fun x => do
    let ub ← withReader (fun c => { c with binders := x.fvarId! :: c.binders }) (lower (b.instantiate1 x))
    return .let_ uv ub

/-- Lower `minor` (a function of the `k` fields of a record bound at de
Bruijn 0) by binding each field with `let_`. `dummy` types the record binder. -/
partial def lowerFields (dummy : Expr) (k : Nat) (fieldTys : List Expr) (minor : Expr) : LowerM UExpr := do
  withLocalDeclD `_rec dummy fun recv => do
    withReader (fun c => { c with binders := recv.fvarId! :: c.binders }) do
      let rec go (j : Nat) (tys : List Expr) (fvs : Array Expr) : LowerM UExpr := do
        match tys with
        | [] => lower (betaHead (mkAppN minor fvs))
        | ty :: rest =>
          withLocalDeclD `_f ty fun fv => do
            -- the record is at index j (j fields bound after it)
            let proj := applyPath (.unwrap (.var j)) (prodPath j k)
            let body ← withReader (fun c => { c with binders := fv.fvarId! :: c.binders }) (go (j + 1) rest (fvs.push fv))
            return .let_ proj body
      go 0 fieldTys #[]

/-- Cases on a variant's nested sum `s` (an expression in the current
context): each alternative binds its leaf record at de Bruijn 0. -/
partial def variantChain (tyE : Expr) : List (List (String × Expr) × Expr) → UExpr → LowerM UExpr
  | [], _ => pure UExpr.unit
  | [(fs, minor)], s => do
    let b ← lowerFields tyE fs.length (fs.map (·.2)) minor
    return UExpr.let_ s b
  | (fs, minor) :: rest, s => do
    let l ← lowerFields tyE fs.length (fs.map (·.2)) minor
    let r ← withLocalDeclD `_r tyE fun rv =>
      withReader (fun c => { c with binders := rv.fvarId! :: c.binders }) (variantChain tyE rest (UExpr.var 0))
    return UExpr.caseSum s l r

/-- `T.casesOn motive major minor₁ … minorₙ` for a non-recursive user type
(#82); `none` when `T` is not one (the caller then rejects it). -/
partial def lowerCasesOn (ind : Name) (args : Array Expr) : LowerM (Option UExpr) := do
  -- #110: `Option.casesOn {α} motive o noneAlt someAlt` ↦ `caseOption`
  if ind == ``Option then
    unless args.size == 5 do
      fail "'Option.casesOn' must be applied to exactly its type, motive, scrutinee and 2 alternatives"
    let elemTy := args[0]!
    let _ ← lowerTy elemTy
    let o ← lower args[2]!
    let noneAlt ← Core.betaReduce args[3]!
    let someAlt ← Core.betaReduce args[4]!
    let n ← lower noneAlt
    let s ← withLocalDeclD `_v elemTy fun v =>
      withReader (fun c => { c with binders := v.fvarId! :: c.binders }) (lower (betaHead (mkApp someAlt v)))
    return some (UExpr.caseOption o n s)
  let env ← getEnv
  let some (.inductInfo iv) := env.find? ind | return none
  if iv.isRec || iv.numParams != 0 || iv.numIndices != 0 then return none
  unless args.size == 2 + iv.ctors.length do
    fail s!"'{ind}.casesOn' must be applied to exactly its motive, scrutinee and {iv.ctors.length} alternatives"
  let major := args[1]!
  -- reduce motive applications in the alternatives' types, e.g.
  -- `(fun _ => Nat) (T.c a)`, so operator instances are recognised
  let minors ← (args.toList.drop 2).mapM fun m => Core.betaReduce m
  let tyE := c0 ind
  if let some cs ← enumCtors? ind then
    let ty ← lowerTy tyE
    let m ← lower major
    let bodies ← withLocalDeclD `_s tyE fun sv =>
      withReader (fun c => { c with binders := sv.fvarId! :: c.binders }) (minors.mapM lower)
    return some (UExpr.let_ m (enumChain ty ((List.range cs.length).zip bodies)))
  if let some (_, fs) ← structFields? ind then
    let m ← lower major
    let some minor := minors.head? | return none
    let b ← lowerFields tyE fs.length (fs.map (·.2)) minor
    return some (UExpr.let_ m b)
  if let some cs ← variantCtors? ind then
    let m ← lower major
    let _ ← lowerTy tyE
    let r ← variantChain tyE ((cs.map (·.2)).zip minors) (UExpr.unwrap m)
    return some r
  return none

/-- Lower `fun acc x => k (lower (f x))` as a `foldl` step: `x` at de
Bruijn 0, the accumulator (of Lean type `accTy`) at 1 (#111). -/
partial def lowerStep (accTy elemTy f : Expr) (k : UExpr → LowerM UExpr) : LowerM UExpr := do
  withLocalDeclD `acc accTy fun a => withLocalDeclD `x elemTy fun xv => do
    withReader (fun c => { c with binders := xv.fvarId! :: a.fvarId! :: c.binders }) do
      k (← lower (mkApp f xv).headBeta)

partial def lowerApp (e : Expr) : LowerM UExpr := do
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  let some f := fn.constName? | fail s!"unsupported application {← showE e}"
  let n := args.size
  -- literals
  if f == ``OfNat.ofNat && n == 3 then
    let some lit := args[1]!.consumeMData.rawNatLit? | fail s!"non-literal OfNat {← showE e}"
    if isConstOf args[0]! ``Nat && args[2]! == mkApp (c0 ``instOfNatNat) (mkRawNatLit lit) then
      return .litNat lit
    if isConstOf args[0]! ``Int && args[2]! == mkApp (c0 ``instOfNat) (mkRawNatLit lit) then
      return .litInt lit
    fail s!"unsupported numeric literal {← showE e}"
  if f == ``Bool.true && n == 0 then return .litBool true
  if f == ``Bool.false && n == 0 then return .litBool false
  if (f == ``Unit.unit && n == 0) || (f == ``PUnit.unit && n == 1) then return .unit
  -- arithmetic
  if n == 6 then
    if let some (_, ty, inst, op) := binTable.find? (fun (g, ty, _, _) => g == f && isConstOf args[0]! ty) then
      unless isConstOf args[1]! ty && isConstOf args[2]! ty && args[3]! == inst do
        fail s!"non-standard instance or types in {← showE e}"
      return .bin op (← lower args[4]!) (← lower args[5]!)
  if f == ``Neg.neg && n == 3 && isConstOf args[0]! ``Int && isConstOf args[1]! ``Int.instNegInt then
    return .un "int.neg" (← lower args[2]!)
  if f == ``Nat.cast && n == 3 && isConstOf args[0]! ``Int && isConstOf args[1]! ``instNatCastInt then
    return .un "nat.toInt" (← lower args[2]!)
  if f == ``Int.ofNat && n == 1 then return .un "nat.toInt" (← lower args[0]!)
  -- booleans
  if (f == ``and || f == ``Bool.and) && n == 2 then return .bin "bool.and" (← lower args[0]!) (← lower args[1]!)
  if (f == ``or || f == ``Bool.or) && n == 2 then return .bin "bool.or" (← lower args[0]!) (← lower args[1]!)
  if (f == ``not || f == ``Bool.not) && n == 1 then return .un "bool.not" (← lower args[0]!)
  if f == ``BEq.beq && n == 4 then
    unless args[1]!.isAppOf ``instBEqOfDecidableEq do fail s!"only BEq derived from DecidableEq is supported: {← showE e}"
    return ← lowerProp (mkApp3 (mkConst ``Eq [levelOne]) args[0]! args[2]! args[3]!)
  if f == ``decide && n == 2 then return ← lowerProp args[0]!
  if f == ``ite && n == 5 then
    let _ ← lowerTy args[0]!
    return .ite (← lowerProp args[1]!) (← lower args[3]!) (← lower args[4]!)
  if f == ``cond && n == 4 then
    let _ ← lowerTy args[0]!
    return .ite (← lower args[1]!) (← lower args[2]!) (← lower args[3]!)
  if f == ``letFun && n == 4 then
    let .lam bn bt bb _ := args[3]!.consumeMData | fail "unexpected `have` shape"
    return ← lowerLet bn bt args[2]! bb
  -- products, sums, options, results
  if f == ``Prod.mk && n == 4 then return .pair (← lower args[2]!) (← lower args[3]!)
  if f == ``Prod.fst && n == 3 then return .fst (← lower args[2]!)
  if f == ``Prod.snd && n == 3 then return .snd (← lower args[2]!)
  if f == ``Sum.inl && n == 3 then return .inl (← lowerTy args[1]!) (← lower args[2]!)
  if f == ``Sum.inr && n == 3 then return .inr (← lowerTy args[0]!) (← lower args[2]!)
  if f == ``Option.none && n == 1 then return .none (← lowerTy args[0]!)
  if f == ``Option.some && n == 2 then return .some (← lower args[1]!)
  if f == ``Except.ok && n == 3 then return .ok (← lowerTy args[0]!) (← lower args[2]!)
  if f == ``Except.error && n == 3 then return .err (← lowerTy args[1]!) (← lower args[2]!)
  -- lists (D20): constructors, structural folds, length
  if f == ``List.nil && n == 1 then return .nil (← lowerTy args[0]!)
  if f == ``List.cons && n == 3 then return .cons (← lower args[1]!) (← lower args[2]!)
  if f == ``List.foldl && n == 5 then
    -- List.foldl {α β} (f : α → β → α) (init : α) (xs : List β)
    let accTy := args[0]!
    let elemTy := args[1]!
    let _ ← lowerTy accTy
    let _ ← lowerTy elemTy
    let step ← withLocalDeclD `acc accTy fun a => withLocalDeclD `x elemTy fun xv => do
      let body := (mkApp2 args[2]! a xv).headBeta
      withReader (fun c => { c with binders := xv.fvarId! :: a.fvarId! :: c.binders }) (lower body)
    return .foldl step (← lower args[3]!) (← lower args[4]!)
  if f == ``List.length && n == 2 then
    let _ ← lowerTy args[0]!
    return .foldl (.bin "nat.add" (.var 1) (.litNat 1)) (.litNat 0) (← lower args[1]!)
  -- #111: map / filter / any / all / find? / append, desugared to `foldl`
  -- (the IR has no other list primitive; `DomainC.Verified.ListDesugar`
  -- relates each fold back to the library function for validation)
  if f == ``List.map && n == 4 then
    let (α, β) := (args[0]!, args[1]!)
    let tb ← lowerTy β
    let step ← lowerStep (listTy β) α args[2]! fun fx => pure (.cons fx (.var 1))
    return revList tb (.foldl step (.nil tb) (← lower args[3]!))
  if f == ``List.filter && n == 3 then
    let α := args[0]!
    let ta ← lowerTy α
    let step ← lowerStep (listTy α) α args[1]! fun px => pure (.ite px (.cons (.var 0) (.var 1)) (.var 1))
    return revList ta (.foldl step (.nil ta) (← lower args[2]!))
  if (f == ``List.any || f == ``List.all) && n == 3 then
    let α := args[0]!
    let _ ← lowerTy α
    let op := if f == ``List.any then "bool.or" else "bool.and"
    let step ← lowerStep (c0 ``Bool) α args[2]! fun px => pure (.bin op (.var 1) px)
    return .foldl step (.litBool (f == ``List.all)) (← lower args[1]!)
  if f == ``List.find? && n == 3 then
    let α := args[0]!
    let ta ← lowerTy α
    let step ← lowerStep (mkApp (mkConst ``Option [levelZero]) α) α args[1]! fun px =>
      pure (.ite px (.some (.var 0)) (.var 1))
    return .foldl step (.none ta) (revList ta (← lower args[2]!))
  if (f == ``List.append && n == 3) || (f == ``HAppend.hAppend && n == 6 && args[0]!.isAppOf ``List) then
    let (α, xs, ys) := if n == 3 then (args[0]!, args[1]!, args[2]!) else (args[0]!.appArg!, args[4]!, args[5]!)
    if n == 6 then
      unless args[3]!.isAppOf ``instHAppendOfAppend && args[3]!.appArg!.isAppOf ``List.instAppend do
        fail s!"non-standard instance in {← showE e}"
    let ta ← lowerTy α
    return .foldl (.cons (.var 0) (.var 1)) (← lower ys) (revList ta (← lower xs))
  -- pattern matching (#82): a matcher is unfolded to its `casesOn` tree
  let env ← getEnv
  -- (the matcher extension is not populated in environments imported by the
  -- worker, so Lean's `match_<n>` auxiliaries are also recognised by name;
  -- unfolding a definition preserves its meaning either way)
  let isMatchAux := match f with
    | .str _ s => s.startsWith "match_" && (s.drop 6).all Char.isDigit && s.length > 6
    | _ => false
  if Lean.Meta.isMatcherCore env f || isMatchAux then
    let some (.defnInfo dv) := env.find? f | fail s!"unsupported matcher '{f}'"
    let v := dv.value.instantiateLevelParams dv.levelParams fn.constLevels!
    return ← lower (betaHead (mkAppN v args))
  -- `T.casesOn` on a non-recursive user type (variant, enum, structure)
  if let .str ind "casesOn" := f then
    if let some r ← lowerCasesOn ind args then return r
    fail s!"pattern matching on '{ind}' is not supported (only enums, structures and non-recursive inductives without parameters); use if/then/else"
  let lastS := f.getString!
  if lastS == "brecOn" || lastS == "binductionOn" || lastS == "rec" || lastS == "recOn" ||
      lastS == "casesOn" || f == ``WellFounded.fix || f == ``WellFounded.fixF then
    fail s!"recursion is not supported ('{f}')"
  -- user types
  if let some (.ctorInfo cv) := env.find? f then
    if let some cs ← enumCtors? cv.induct then
      if n == 0 then
        let ty ← lowerTy (c0 cv.induct)
        return .enumLit ty (cs.idxOf f)
    if let some (_, fs) ← structFields? cv.induct then
      if n == fs.length then
        return .wrap (← lowerTy (c0 cv.induct)) (nestPair (← args.toList.mapM lower))
    if let some cs ← variantCtors? cv.induct then
      if n == cv.numFields then
        let vty ← lowerTy (c0 cv.induct)
        let .named _ cn inner := vty | fail "variant type"
        let some alts := inner.alternatives cn.length | fail "variant type"
        let idx := cs.findIdx (·.1 == f)
        let some leafTy := alts[idx]? | fail "variant constructor"
        return .wrap vty (inject alts idx (.wrap leafTy (nestPair (← args.toList.mapM lower))))
    fail s!"unsupported constructor application {← showE e}"
  if let some info := env.getProjectionFnInfo? f then
    if info.fromClass then
      fail s!"type class method '{f}' is not in the allow-list"
    if n == info.numParams + 1 then
      let some (.ctorInfo cv) := env.find? info.ctorName | fail "bad projection"
      if let some (_, fs) ← structFields? cv.induct then
        return applyPath (.unwrap (← lower args[n-1]!)) (prodPath info.i fs.length)
    fail s!"unsupported projection {← showE e}"
  match env.find? f with
  | some (.defnInfo _) =>
    let mod ← declModule? f
    if mod.map isCoreModule |>.getD false then
      fail s!"library constant '{f}' is not in the allow-list"
    lowerCall f args
  | some (.opaqueInfo _) => fail s!"opaque/partial definition '{f}' is not supported"
  | some (.axiomInfo _) => fail s!"axiom '{f}' cannot be lowered"
  | some (.recInfo _) => fail s!"recursor '{f}' (recursion or match) is not supported"
  | _ => fail s!"unsupported constant '{f}'"

/-- Lower a user definition and append it to the definition table. -/
partial def lowerDeclCore (n : Name) (exported : Bool) : LowerM Unit := do
  let ctx ← read
  if ctx.stack.contains n then fail s!"recursion through '{n}' is not supported"
  withReader (fun _ => { decl := n, stack := n :: ctx.stack }) do
    let some ci := (← getEnv).find? n | fail s!"unknown declaration '{n}'"
    let .defnInfo dv := ci | fail s!"'{n}' is not a definition"
    unless dv.levelParams.isEmpty do fail "universe-polymorphic definitions are not supported"
    if (← getEnv).isProjectionFn n then fail "projection functions are not entry points"
    let arity ← forallTelescope dv.type fun xs _ => pure xs.size
    lambdaTelescope dv.value fun xs body => do
      unless xs.size == arity do
        fail s!"definition must bind all {arity} parameters explicitly (found {xs.size})"
      let mut tys := #[]
      for x in xs do
        let ld ← x.fvarId!.getDecl
        unless ld.binderInfo.isExplicit do
          fail s!"implicit/instance parameter '{ld.userName}' is not supported"
        tys := tys.push (← lowerTy ld.type)
      let resTy ← lowerTy (← inferType body)
      let paths := (List.range xs.size).map (prodPath · xs.size)
      let params := xs.toList.map (·.fvarId!) |>.zip paths
      let ub ← withReader (fun c => { c with binders := [], params }) (lower body)
      let names ← xs.toList.mapM fun x => do pure (← x.fvarId!.getDecl).userName.eraseMacroScopes.toString
      let ud : UDef := { id := n.toString, param := nestProd tys.toList, result := resTy, body := ub,
                         export_ := exported, paramNames := some names }
      let ptys ← xs.toList.mapM fun x => do renderType (← instantiateMVars (← x.fvarId!.getDecl).type)
      let rty ← renderType (← instantiateMVars (← inferType body))
      let sig : LeanSig := { id := n.toString, decl := n, params := ptys, result := rty }
      modify fun st => { st with defs := st.defs.push ud, sigs := st.sigs.push sig }

end

/-- IR type of a Lean type constant (event schemas, E07). -/
def lowerTypeOf (n : Name) : MetaM (Except Diag Ty) := do
  return ← ((lowerTy (mkConst n)).run { decl := n }).run' {} |>.run

/-- Lower explicitly requested entry points (sharing one definition table,
so every function is lowered once) and re-type-check the module. Helpers
reached only through calls are included with `export_ := false`. -/
def lowerDeclsWithSigs (ns : List Name) : MetaM (Except Diag (List Def × List LeanSig)) := do
  let act : LowerM Unit := do
    for n in ns do
      if (← get).defs.any (·.id == n.toString) then
        modify fun st => { st with defs := st.defs.map fun d => if d.id == n.toString then { d with export_ := true } else d }
      else
        withReader (fun _ => { decl := n }) (lowerDeclCore n true)
  match ← ((act.run { decl := ns.headD Name.anonymous }).run {}).run with
  | .error d => return .error d
  | .ok (_, st) =>
    match checkModule st.defs.toList with
    | .ok ds => return .ok (ds, st.sigs.toList)
    | .error msg => return .error { decl := ns.headD Name.anonymous, message := s!"lowered IR failed to type-check: {msg}" }

def lowerDecls (ns : List Name) : MetaM (Except Diag (List Def)) := do
  return (← lowerDeclsWithSigs ns).map (·.1)

/-- Lower a single entry point; returns its definition (helpers are inlined
by reference in its typed body). -/
def lowerDecl (n : Name) : MetaM (Except Diag Def) := do
  match ← lowerDecls [n] with
  | .error d => return .error d
  | .ok ds => match ds.find? (·.id == n.toString) with
    | some d => return .ok d
    | none => return .error { decl := n, message := "internal: entry missing after lowering" }

end DomainC.Frontend
