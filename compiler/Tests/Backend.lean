import DomainC.Backend.TypeScript
import DomainC.Graph.Mermaid
import DomainC.Verification.Gate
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

-- Test-only: a fabricated "proved" obligation passes the gate (the gate is a
-- guard against accidental misuse, not against fabricated records).
open DomainC.Verification DomainC.Protocol in
def provedObs : Array Obligation := #[{ id := "t", status := "proved", decl := "t" }]

open DomainC.Verification in
def orderV : Option VerifiedMachine :=
  (certifyMachine "Domain.Order" Domain.Order.machine.toData provedObs #[]).toOption

#guard orderV.isSome
#guard (orderV.bind fun v => (TypeScript.emit v).toOption) == (orderV.bind fun v => (TypeScript.emit v).toOption)
#guard (orderV.map fun v => (TypeScript.emit v).toBool) == some true
#guard (orderV.map fun v => (Graph.Mermaid.emit v).toBool) == some true

-- The gate refuses: no obligations, a rejected obligation, or diagnostics.
open DomainC.Verification DomainC.Protocol in
#guard !(certifyMachine "x" Domain.Order.machine.toData #[] #[]).toBool
open DomainC.Verification DomainC.Protocol in
#guard !(certifyMachine "x" Domain.Order.machine.toData #[{ id := "t", status := "rejected", decl := "t" }] #[]).toBool
open DomainC.Verification DomainC.Protocol in
#guard !(certifyMachine "x" Domain.Order.machine.toData provedObs #[{ code := "E", message := "m" }]).toBool

-- Data validation rejects a reserved type name and a malformed table.
#guard !(TypeScript.validate { Domain.Order.machine.toData with stateName := "Result" }).toBool
#guard !(TypeScript.validate { Domain.Order.machine.toData with rows := [] }).toBool
#guard !(TypeScript.validate { Domain.Order.machine.toData with initial := "nope" }).toBool
