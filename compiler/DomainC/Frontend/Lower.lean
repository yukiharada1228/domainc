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
  -- recursion and pattern matching are rejected with dedicated diagnostics
  let env ← getEnv
  if Lean.Meta.isMatcherCore env f then
    fail s!"match expressions are not supported yet ('{f}'); use if/then/else"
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
