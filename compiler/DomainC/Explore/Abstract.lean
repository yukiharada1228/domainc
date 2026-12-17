import DomainC.IR.Value
import DomainC.TestGen
/-!
# Abstract state graph for data deciders (D21)

For entries whose state space is infinite, a user-supplied abstraction
`absState : State → AbsState` (a finite enum) is applied to sampled
concrete transitions: for every sampled state `s` and command `c`,
`decide s c` (IR evaluator) gives events, `evolve` folds them, and the edge
`absState s --c.kind--> absState s'` is recorded with a witness.

This is an **under-approximation of the observed behaviour**: every edge is
realised by a concrete witness, but a missing edge or an unreached abstract
state proves nothing (plan §8: no reachability guarantee for guarded
abstract graphs).
-/
namespace DomainC.Explore
open Lean DomainC.IR

structure AbsEdge where
  src : String
  label : String
  dst : String
  witness : Json

/-- Label of a command: its `kind` field when it is a record with one,
otherwise the compact JSON. -/
def cmdLabel (c : Json) : String :=
  match c.getObjValAs? String "kind" with
  | .ok k => k
  | .error _ => c.compress

/-- #116: the constructor name of a variant value in its wire form (a
right-nested sum: `Inl` picks the current constructor, `Inr` moves on). -/
def variantCtorName (cs : List String) (j : Json) : Option String :=
  go cs j
where
  go : List String → Json → Option String
    | [], _ => none
    | [c], _ => some c
    | c :: rest, v =>
      match v.getObjValAs? String "_tag" with
      | .ok "Inl" => some c
      | .ok "Inr" => (v.getObjVal? "value").toOption.bind (go rest)
      | _ => none

/-- Label of a command of type `cTy`: the constructor of a variant, the
`kind` field of a record, otherwise the compact JSON. -/
def cmdLabelOf (cTy : Ty) (c : Json) : String :=
  match cTy with
  | t@(.named _ cs _) =>
    if t.isVariant then (variantCtorName cs c).getD (cmdLabel c) else cmdLabel c
  | _ => cmdLabel c

def absName (j : Json) : String := match j.getStr? with
  | .ok s => s
  | .error _ => j.compress

/-- Build the observed abstract graph from IR definitions:
`decide : (S × C) → Result E (List Ev)`, `evolve : (S × Ev) → S`,
`abs : S → AbsState`. -/
def abstractGraph (decide evolve abs : Def) (domain : Option Def) (cap : Nat := 64)
    (depth : Nat := 2) (maxStates : Nat := 256) :
    Except String (List AbsEdge × List String) := do
  let .prod sTy cTy := decide.param | throw "decide must take (state, command)"
  let mut states : List Json := []
  for s in TestGen.samples cap sTy do
    match domain with
    | none => states := states ++ [s]
    | some dom =>
      if (← dom.evalJson s) == Json.bool true then states := states ++ [s]
  let cmds := TestGen.samples cap cTy
  let mut edges : List AbsEdge := []
  let mut seenAbs : List String := []
  -- #117: states reached by accepted commands are explored too (bounded
  -- breadth-first: `depth` rounds, at most `maxStates` states in all), so
  -- abstract states that only commands produce get outgoing edges. Reached
  -- states come from real transitions; nothing is claimed about the rest.
  let mut seen : List Json := states
  let mut frontier := states
  for _ in [0:depth + 1] do
    let mut next : List Json := []
    for s in frontier do
      let a0 := absName (← abs.evalJson s)
      unless seenAbs.contains a0 do seenAbs := seenAbs ++ [a0]
      for c in cmds do
        let r ← decide.evalJson (Json.arr #[s, c])
        match r.getObjValAs? String "_tag" with
        | .ok "Ok" =>
          let evs ← (r.getObjValAs? (Array Json) "value")
          let mut st := s
          for ev in evs do
            st ← evolve.evalJson (Json.arr #[st, ev])
          let a1 := absName (← abs.evalJson st)
          unless seenAbs.contains a1 do seenAbs := seenAbs ++ [a1]
          let lbl := cmdLabelOf cTy c
          unless edges.any (fun e => e.src == a0 && e.label == lbl && e.dst == a1) do
            edges := edges ++ [{ src := a0, label := lbl, dst := a1, witness := Json.mkObj [("state", s), ("command", c)] }]
          if seen.length < maxStates && !seen.contains st then
            seen := seen ++ [st]
            next := next ++ [st]
        | _ => pure ()
    frontier := next
  return (edges, seenAbs)

def abstractMermaid (edges : List AbsEdge) (absStates : List String) : String :=
  let header := ["%% Abstract state graph (observed transitions on sampled states).",
                 "%% Every edge has a concrete witness; missing edges / unreached states prove NOTHING.",
                 "stateDiagram-v2"]
  let nodes := absStates.map fun a => s!"  state {a}"
  let es := edges.map fun e => s!"  {e.src} --> {e.dst} : {e.label}"
  "\n".intercalate (header ++ nodes ++ es) ++ "\n"

end DomainC.Explore
