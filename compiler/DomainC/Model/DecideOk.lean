import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Match.MatcherApp.Basic
/-!
# `decide_ok`: the routine part of a data decider's `step_preserves` (#200)

Inside `decider.step_preserves_of Inv fun s c evs hs hd => …`, the hypothesis
`hd : decider.decide s c = .ok evs` (or the user's `decide s c = .ok evs`) is
unfolded and split until each branch ends in `.error _` (closed) or `.ok l`
(kept). For every kept branch:

- the condition of an `if` whose other side was `.error e` is named `h_e`
  (`h_insufficientStock : ¬ i.stock < i.reserved + qty`); a second condition
  guarding the same error is `h_e_2`, and so on;
- a value bound by a `match` arm keeps the name written in the pattern
  (`| some i => …` gives `i`), and the equation of the match is named after
  the function matched on (`h_findItem : findItem s sku = some i`);
- `evs` is replaced by the events of the branch and the goal is unfolded to
  one `evolve` step per event (`evolveAll`, `List.foldl`, the decider and its
  `evolve`).

Names depend on the error constructors, the pattern names and the matched
functions, not on the order of the branches, so adding an unrelated branch or
reordering independent conditions keeps the proof working. If a branch can
neither be split nor closed, the error names the goal (the command when used
after `cases c`) and the conditions taken so far. The tactic only runs
`simp only`, `split`, `subst` and `simp` on `Except` constructors: it adds no
axioms.
-/
namespace DomainC.DecideOk
open Lean Meta Elab Tactic

private def lastStr (n : Name) : String :=
  match n.eraseMacroScopes with
  | .str _ s => s
  | n => toString n

/-- The constructor (or head constant) of `x` in `Except.error x = _`. -/
private def errorOf? (ty : Expr) : MetaM (Option Name) := do
  let some (_, lhs, _) := (← instantiateMVars ty).eq? | return none
  if lhs.isAppOfArity ``Except.error 3 then
    return some (lhs.appArg!.getAppFn.constName?.getD `error)
  return none

private def isOk (ty : Expr) : MetaM Bool := do
  let some (_, lhs, _) := (← instantiateMVars ty).eq? | return false
  return lhs.isAppOfArity ``Except.ok 3

private def hypType (g : MVarId) (hd : Name) : MetaM Expr := g.withContext do
  let some d := (← getLCtx).findFromUserName? hd
    | throwError "decide_ok: no hypothesis named {hd}"
  instantiateMVars d.type

/-- A name not yet used by an accessible hypothesis of `g`. -/
private def fresh (g : MVarId) (base : String) : MetaM Name := g.withContext do
  let lctx ← getLCtx
  let used (n : Name) := lctx.any fun d => !d.isImplementationDetail && d.userName == n
  if !used (Name.mkSimple base) then return Name.mkSimple base
  let mut i := 2
  while used (Name.mkSimple s!"{base}_{i}") do i := i + 1
  return Name.mkSimple s!"{base}_{i}"

/-- The binder names the user wrote in the patterns of each arm of the first
`match` in `e` (`| some i => …` gives `[i]`). -/
private def patternNames (e : Expr) : MetaM (Array (Array Name)) := do
  let env ← getEnv
  let some m := e.find? fun x => match x.getAppFn.constName? with
      | some c => (Lean.Meta.Match.Extension.getMatcherInfo? env c).isSome
      | none => false
    | return #[]
  let some app ← matchMatcherApp? m | return #[]
  app.alts.mapIdxM fun k alt => do
    let n := app.altNumParams[k]!
    let mut names := #[]
    let mut a := alt
    for _ in [0:n] do
      match a with
      | .lam bn _ b _ => names := names.push bn; a := b
      | _ => pure ()
    return names

/-- Name the hypotheses a split introduced in `g` (see the module doc). -/
private def nameNew (g : MVarId) (before : Array FVarId) (hd : Name) (err? : Option Name)
    (pats : Array Name) : MetaM (MVarId × Array Name) := do
  let news ← g.withContext do
    return (← getLCtx).decls.toArray.filterMap fun
      | some d => if !d.isImplementationDetail && !before.contains d.fvarId && d.userName != hd
          then some d else none
      | none => none
  let mut g := g
  let mut names := #[]
  -- the generalized discriminant of a `match` is dropped when nothing uses it
  let mut kept := #[]
  for d in news do
    if !(← g.withContext (isProp d.type)) then
      if let some g' ← observing? (g.clear d.fvarId) then g := g'; continue
    kept := kept.push d
  let mut pi := 0
  for d in kept do
    let ty ← instantiateMVars d.type
    let base ← g.withContext do
      if ← isProp ty then
        if let some (_, lhs, rhs) := ty.eq? then
          if let some f := lhs.getAppFn.constName? then
            if (← whnfR (← inferType rhs)).isConstOf ``Bool |>.not then
              if rhs.getAppFn.isConst then return some s!"h_{lastStr f}"
        match err? with
        | some e => return some s!"h_{lastStr e}"
        | none => return some "h_cond"
      else
        return none
    let base ← match base with
      | some b => pure b
      | none => do
        let b := if h : pi < pats.size then lastStr pats[pi] else lastStr d.userName
        pi := pi + 1
        pure (if b.startsWith "_" || b == "x" then lastStr d.userName else b)
    let n ← fresh g base
    g ← g.rename d.fvarId n
    names := names.push n
  return (g, names)

/-- The data decider constant in `DomainC.DataDecider.evolveAll d …` in the goal. -/
private def deciderIn (g : MVarId) : MetaM (Option Name) := do
  let t ← instantiateMVars (← g.getType)
  let some e := t.find? (·.isAppOf `DomainC.DataDecider.evolveAll) | return none
  return e.getAppArgs[4]? >>= (·.getAppFn.constName?)

/-- The `decide` and `evolve` constants of a decider defined as `⟨initial, decide, evolve⟩`. -/
private def fieldsOf (d : Name) : MetaM (Option Name × Option Name) := do
  let some v := (← getConstInfo d).value? | return (none, none)
  let v := v.getAppArgs
  if v.size < 3 then return (none, none)
  return (v[v.size - 2]!.getAppFn.constName?, v[v.size - 1]!.getAppFn.constName?)

private def simpOnly (lemmas : Array Name) (loc? : Option Name) : TacticM Unit := do
  let ids : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ←
    lemmas.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  match loc? with
  | some h => evalTactic (← `(tactic| simp only [$ids,*] at $(mkIdent h):ident))
  | none => evalTactic (← `(tactic| simp only [$ids,*]))

private partial def go (hd : Name) (unfoldEv : Array Name) (tag : Name) (path : Array Name) :
    TacticM (Array MVarId) := do
  let g ← getMainGoal
  let ty ← hypType g hd
  if (← errorOf? ty).isSome then
    evalTactic (← `(tactic| simp at $(mkIdent hd):ident))
    return #[]
  if ← isOk ty then
    evalTactic (← `(tactic| simp only [Except.ok.injEq] at $(mkIdent hd):ident))
    evalTactic (← `(tactic| subst $(mkIdent hd):ident))
    try simpOnly (#[`DomainC.DataDecider.evolveAll, ``List.foldl] ++ unfoldEv) none catch _ => pure ()
    return (← getGoals).toArray
  let before ← g.withContext do return (← getLCtx).getFVarIds
  let pats ← g.withContext (patternNames ty)
  try evalTactic (← `(tactic| split at $(mkIdent hd):ident))
  catch _ =>
    let msg ← g.withContext do
      addMessageContext m!"decide_ok: case '{tag}': after the conditions {path.toList} the decision is neither `.ok` nor `.error` and cannot be split further:{indentExpr ty}"
    throwError msg
  let gs ← getGoals
  -- the error on the other side of a two-way split names the condition
  let errs ← gs.mapM fun g' => do errorOf? (← hypType g' hd)
  let mut out := #[]
  for g' in gs, e? in errs, k in [0:gs.length] do
    let other? := if gs.length == 2 then (errs.filter (· != e?)).head?.join else none
    let (g'', names) ← nameNew g' before hd (if e?.isSome then none else other?) (pats[k]?.getD #[])
    setGoals [g'']
    out := out ++ (← go hd unfoldEv tag (path ++ names))
  return out

/-- `decide_ok hd`: unfold and split `hd : decide s c = .ok evs`, close the
error branches, name the conditions, and unfold `evolve` in each remaining
goal. See the module documentation. -/
elab "decide_ok " hd:ident : tactic => do
  let g ← getMainGoal
  let hn := hd.getId
  let some d ← deciderIn g
    | throwError "decide_ok: the goal does not mention `DataDecider.evolveAll <decider> …`"
  let (dec?, ev?) ← fieldsOf d
  let ty ← hypType g hn
  let some (_, lhs, _) := ty.eq? | throwError "decide_ok: {hn} is not an equation"
  let mut unfoldHd := #[]
  if lhs.isAppOf `DomainC.DataDecider.decide then unfoldHd := unfoldHd.push d
  if let some dec := dec? then unfoldHd := unfoldHd.push dec
  try simpOnly unfoldHd hn catch _ => pure ()
  let unfoldEv := #[d] ++ ev?.toArray
  let tag ← g.getTag
  let goals ← go hn unfoldEv tag #[]
  for g' in goals, i in [0:goals.size] do
    g'.setTag (if goals.size > 1 then tag ++ Name.mkSimple s!"ok{i+1}" else tag)
  setGoals goals.toList

end DomainC.DecideOk
