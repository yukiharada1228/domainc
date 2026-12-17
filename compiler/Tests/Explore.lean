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
#guard cmdLabelOf cmdTy (inr (inr Json.null)) == "close"
-- records with a `kind` field keep their label
#guard cmdLabelOf (.named "R" ["kind", "day"] (.prod (.enum "K" ["a", "b"]) .nat))
  (Json.mkObj [("kind", "b"), ("day", natJ 1)]) == "b"
end
