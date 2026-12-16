import DomainC.Explore.BFS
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
