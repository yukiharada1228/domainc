import DomainC
import Account
/-! Self-test for translation validation (D17): the real lowering of Account
validates; a deliberately wrong IR (withdraw's body replaced by deposit's,
same types) must be rejected. Exit 0 iff both hold. -/
open Lean DomainC

def main : IO UInt32 := do
  let env ← Verification.loadEnv #[`Account, `DomainC]
  let ctx : Core.Context := { fileName := "<tv-selftest>", fileMap := default }
  let ns := [``Domain.Account.deposit, ``Domain.Account.withdraw, ``Domain.Account.netChange]
  let (res, _, _) ← (Frontend.lowerDeclsWithSigs ns).toIO ctx { env }
  let .ok (defs, sigs) := res | IO.eprintln "lowering failed"; return 1
  let (ok, msgs) ← Verified.validateLowering `Account defs sigs
  IO.println s!"{if ok then "PASS" else "FAIL"} genuine lowering validates {msgs.take 2}"
  -- mutation: give withdraw the body of deposit
  let some dep := defs.find? (·.id == "Domain.Account.deposit") | return 1
  let mutated := defs.map fun d =>
    if d.id == "Domain.Account.withdraw" then
      if h : d.param = dep.param ∧ d.result = dep.result then { d with body := h.1 ▸ h.2 ▸ dep.body } else d
    else d
  let (okM, _) ← Verified.validateLowering `Account mutated sigs
  IO.println s!"{if okM then "FAIL" else "PASS"} wrong lowering is rejected"
  return if ok && !okM then 0 else 1
