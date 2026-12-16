import DomainC.Backend.TypeScript
import DomainC.Graph.Mermaid
import Order
/-! Compile-time unit tests (`#guard`) for identifier policy and emitters. -/
open DomainC DomainC.Backend

#guard isAsciiIdent "draft"
#guard !isAsciiIdent ""
#guard !isAsciiIdent "1abc"
#guard !isAsciiIdent "a-b"
#guard !isAsciiIdent "ä"
#guard !isAsciiIdent "a\"b"
#guard (checkIdent "t" "class").toBool == false
#guard (checkIdent "t" "Result").toBool == false
#guard (checkIdent "s" "end" mermaidReserved).toBool == false
#guard (checkDistinct "x" ["a", "b", "a"]).toBool == false
#guard (checkDistinct "x" ["a", "b"]).toBool

-- Emission is a pure function: same input, same bytes.
#guard (TypeScript.emit Domain.Order.machine "Domain.Order").toOption ==
       (TypeScript.emit Domain.Order.machine "Domain.Order").toOption
#guard (TypeScript.emit Domain.Order.machine "Domain.Order").toBool
#guard (Graph.Mermaid.emit Domain.Order.machine).toBool

-- A machine with a reserved type name is rejected.
def badMachine : Machine := { Domain.Order.machine with stateName := "Result" }
#guard (TypeScript.emit badMachine "Bad").toBool == false
