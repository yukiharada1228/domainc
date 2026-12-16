import DomainC.Verification.Audit
import Tests.Fixtures.SorryOrder
import Tests.Fixtures.NativeDecide
/-! Self-test for the axiom audit. Exit code 0 iff all expectations hold. -/
open Lean DomainC.Verification

def expect (env : Environment) (n : Name) (want : String) : IO Bool := do
  let got := match auditConst env n with
    | .ok _ => "ok" | .missing => "missing" | .rejected _ _ => "rejected"
  let pass := got == want
  IO.println s!"{if pass then "PASS" else "FAIL"} audit {n}: expected {want}, got {got}"
  return pass

def main : IO UInt32 := do
  let env ← loadEnv #[`Tests.Fixtures.SorryOrder, `Tests.Fixtures.NativeDecide]
  let cases : List (Name × String) := [
    (``Domain.Order.spec, "ok"),
    (``Domain.Order.shipped_cannot_cancel, "ok"),
    (``Test.SorryOrder.bogus, "rejected"),
    (``Test.SorryOrder.spec, "rejected"),
    (``Test.NativeDecide.viaNative, "rejected"),
    (``Test.NativeDecide.viaDecide, "ok"),
    (``Test.NativeDecide.viaAxiom, "rejected"),
    (`Does.Not.Exist, "missing")]
  let mut ok := true
  for (n, w) in cases do
    ok := (← expect env n w) && ok
  return if ok then 0 else 1
