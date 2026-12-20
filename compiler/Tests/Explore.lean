import DomainC.Explore.BFS
import DomainC.Explore.Abstract
/-! Unit tests for the BFS explorer (D12). -/
open DomainC DomainC.Explore

/-- a --x--> b --x--> c --x--> d ;  a --y--> d (shortcut) ; e unreachable. -/
def g : MachineData :=
  { stateName := "S", commandName := "C", errorName := "E",
    states := ["a", "b", "c", "d", "e"], commands := ["x", "y"], errors := ["no"], initial := "a",
    rows := [("a", "x", true, "b"), ("a", "y", true, "d"), ("b", "x", true, "c"), ("b", "y", false, "no"),
             ("c", "x", true, "d"), ("c", "y", false, "no"), ("d", "x", false, "no"), ("d", "y", false, "no"),
             ("e", "x", true, "a"), ("e", "y", false, "no")] }

def outcomeTag : Outcome → String
  | .complete => "complete" | .inconclusive => "inconclusive"
  | .counterexample p => s!"cex {p.map (·.command)}"

#guard outcomeTag (bfs g ["d"] 100).outcome == "cex [y]"            -- shortest, not x,x,x
#guard outcomeTag (bfs g ["c"] 100).outcome == "cex [x, x]"
#guard outcomeTag (bfs g [] 100).outcome == "complete"
#guard (bfs g [] 100).visited == ["a", "b", "d", "c"]
#guard !((bfs g [] 100).visited.contains "e")                        -- unreachable
#guard outcomeTag (bfs g ["e"] 100).outcome == "complete"            -- unreachable bad state is fine
#guard outcomeTag (bfs g [] 2).outcome == "inconclusive"
#guard outcomeTag (bfs g ["a"] 100).outcome == "cex []"              -- initial state violates
#guard replayPath g [{ state := "a", command := "x", next := "b" }, { state := "b", command := "x", next := "c" }] == some "c"
#guard replayPath g [{ state := "a", command := "y", next := "b" }] == none   -- not a table row

/-! #116: edge labels of variant commands are constructor names. -/
open Lean in
section
def cmdTy : DomainC.IR.Ty :=
  .named "C" ["receive", "ship", "close"]
    (.sum (.named "C.receive" ["sku", "qty"] (.prod .nat .nat))
      (.sum (.named "C.ship" ["order"] .nat) (.named "C.close" [] .unit)))
def natJ (n : Nat) : Json := Json.mkObj [("$nat", toString n)]
def inl (v : Json) : Json := Json.mkObj [("_tag", "Inl"), ("value", v)]
def inr (v : Json) : Json := Json.mkObj [("_tag", "Inr"), ("value", v)]

#guard cmdLabelOf cmdTy (inl (Json.mkObj [("sku", natJ 1), ("qty", natJ 2)])) == "receive"
#guard cmdLabelOf cmdTy (inl (Json.mkObj [("sku", natJ 9), ("qty", natJ 0)])) == "receive"   -- payload ignored
#guard cmdLabelOf cmdTy (inr (inl (Json.mkObj [("order", natJ 3)]))) == "ship"
#guard cmdLabelOf cmdTy (inr (inr Lean.Json.null)) == "close"
-- records with a `kind` field keep their label
#guard cmdLabelOf (.named "R" ["kind", "day"] (.prod (.enum "K" ["a", "b"]) .nat))
  (Json.mkObj [("kind", "b"), ("day", natJ 1)]) == "b"
end

/-! #129: product samples vary the relation between components. -/
open Lean in
section
def natOf (j : Json) : Option Nat := (j.getObjValAs? String "$nat").toOption.bind String.toNat?

/-- Components of a right-nested product sample `[a, [b, [c, …]]]`. -/
partial def flatTuple (j : Json) : List Json :=
  match j.getArr? with
  | .ok #[a, b] => a :: flatTuple b
  | _ => [j]

def pairSamples : List (Nat × Nat) :=
  (DomainC.TestGen.samples 64 (.prod .nat .nat)).filterMap fun j =>
    match flatTuple j with
    | [a, b] => do pure (← natOf a, ← natOf b)
    | _ => none

#guard pairSamples.any fun (a, b) => a < b
#guard pairSamples.any fun (a, b) => b < a

/-- A record of five naturals (like `book id room user start stop`). -/
def five : DomainC.IR.Ty := .prod .nat (.prod .nat (.prod .nat (.prod .nat .nat)))
def fiveSamples : List (List Nat) :=
  (DomainC.TestGen.samples 64 five).filterMap fun j => (flatTuple j).mapM natOf

#guard fiveSamples.any fun xs => xs.length == 5 && xs[3]! < xs[4]!
#guard fiveSamples.any fun xs => xs.length == 5 && xs[4]! < xs[3]!
-- #138: the first component takes every boundary value
#guard DomainC.TestGen.natSamples.all fun v => fiveSamples.any fun xs => xs.head? == some v
#guard (fiveSamples.map (·[2]!)).eraseDups.length ≥ 3
-- #140: fixing any component leaves at least 3 values of the first (key)
-- component, e.g. several ids for one user, and at least 2 of every other
def othersAtLeast (k n : Nat) : Bool := (List.range 5).all fun i => i == k ||
  (fiveSamples.map (·[i]!)).eraseDups.all fun v =>
    ((fiveSamples.filter (·[i]! == v)).map (·[k]!)).eraseDups.length ≥ n
#guard othersAtLeast 0 3
#guard (List.range 5).all fun k => othersAtLeast k 2
end

/-! #148: every alternative of a variant gets a fair share of the samples
(previously the k-th of n alternatives got about 1/2^(k+1)). -/
#guard DomainC.TestGen.roundRobin [[1, 2, 3], [4], [5, 6]] == [1, 4, 5, 2, 6, 3]
def sixTy : DomainC.IR.Ty :=
  .named "C" ["a", "b", "c", "d", "e", "f"]
    (.sum (.named "C.a" ["x", "y", "z"] (.prod .nat (.prod .nat .nat)))
      (.sum (.named "C.b" ["x", "y"] (.prod .nat .nat))
        (.sum (.named "C.c" ["x"] .nat)
          (.sum (.named "C.d" ["x", "y"] (.prod .nat .nat))
            (.sum (.named "C.e" ["x"] .nat) (.named "C.f" ["x"] .nat))))))
def sixLabels : List String := (DomainC.TestGen.samples 64 sixTy).map (cmdLabelOf sixTy)
#guard ["a", "b", "c", "d", "e", "f"].all fun l => (sixLabels.filter (· == l)).length ≥ min 6 DomainC.TestGen.natSamples.length
#guard DomainC.TestGen.altIndex 6 (inr (inr (inr (inr (inr Lean.Json.null))))) == 5
#guard DomainC.TestGen.altIndex 6 (inr (inl Lean.Json.null)) == 1
