import DomainC
import Account
import Bank
import Tests.Fixtures.DivMod
import Tests.Fixtures.TwoRecords
import Tests.Fixtures.ManyEnums
import Tests.Fixtures.Variants
import Tests.Fixtures.Options
import Tests.Fixtures.ListOps
import Tests.Fixtures.Helpers
import Tests.Fixtures.SingleField
import Tests.Fixtures.EnumWildcard
/-! Self-test for translation validation (D17): the real lowering of Account
validates; a deliberately wrong IR (withdraw's body replaced by deposit's,
same types) must be rejected. Exit 0 iff both hold. -/
open Lean DomainC

def ctx : Core.Context := { fileName := "<tv-selftest>", fileMap := default }

def check_account : IO Bool := do
  let env ← Verification.loadEnv #[`Account, `DomainC]
  let ns := [``Domain.Account.deposit, ``Domain.Account.withdraw, ``Domain.Account.netChange]
  let (res, _, _) ← (Frontend.lowerDeclsWithSigs ns).toIO ctx { env }
  let .ok (defs, sigs) := res | IO.eprintln "lowering failed"; return false
  let (ok, msgs) ← Verified.validateLowering `Account defs sigs
  IO.println s!"{if ok then "PASS" else "FAIL"} genuine lowering validates {msgs.take 2}"
  -- mutation: give withdraw the body of deposit
  let some dep := defs.find? (·.id == "Domain.Account.deposit") | return false
  let mutated := defs.map fun d =>
    if d.id == "Domain.Account.withdraw" then
      if h : d.param = dep.param ∧ d.result = dep.result then { d with body := h.1 ▸ h.2 ▸ dep.body } else d
    else d
  let (okM, _) ← Verified.validateLowering `Account mutated sigs
  IO.println s!"{if okM then "FAIL" else "PASS"} wrong lowering is rejected"
  return ok && !okM

def check_bank : IO Bool := do
  -- #71: Bank (records with enum fields, folds over records)
  let envB ← Verification.loadEnv #[`Bank, `DomainC]
  let nsB := [``Domain.Bank.decide, ``Domain.Bank.evolve, ``Domain.Bank.replay, ``Domain.Bank.totalDeposited]
  let (resB, _, _) ← (Frontend.lowerDeclsWithSigs nsB).toIO ctx { env := envB }
  let .ok (defsB, sigsB) := resB | IO.eprintln "Bank lowering failed"; return false
  let (okB, msgsB) ← Verified.validateLowering `Bank defsB sigsB
  IO.println s!"{if okB then "PASS" else "FAIL"} Bank lowering validates {msgsB.take 1}"
  -- mutation: swap the deposited/withdrawn effects by giving evolve a wrong body
  -- (replace evolve's body by the identity on the state component)
  -- mutation: evolve ignores the event (returns the state unchanged)
  let mutU := defsB.map fun d =>
    if d.id == "Domain.Bank.evolve" then { d.erase with body := .fst (.var 0) } else d.erase
  let .ok mutB := IR.checkModule mutU | IO.eprintln "mutation does not type-check"; return false
  let (okMB, _) ← Verified.validateLowering `Bank mutB sigsB
  IO.println s!"{if okMB then "FAIL" else "PASS"} wrong Bank lowering is rejected"
  return okB && !okMB

def check_divmod : IO Bool := do
  -- #81: Nat division and remainder
  let envD ← Verification.loadEnv #[`Tests.Fixtures.DivMod, `DomainC]
  let nsD := [``DivModFix.prorate, ``DivModFix.leftover]
  let (resD, _, _) ← (Frontend.lowerDeclsWithSigs nsD).toIO ctx { env := envD }
  let .ok (defsD, sigsD) := resD | IO.eprintln "DivMod lowering failed"; return false
  let (okD, msgsD) ← Verified.validateLowering `Tests.Fixtures.DivMod defsD sigsD
  IO.println s!"{if okD then "PASS" else "FAIL"} div/mod lowering validates {msgsD.take 2}"
  -- mutation: leftover computes division instead of remainder
  let mutDU := defsD.map fun d =>
    if d.id == "DivModFix.leftover" then { d.erase with body := .bin "nat.div" (.fst (.var 0)) (.snd (.var 0)) } else d.erase
  let .ok mutD := IR.checkModule mutDU | IO.eprintln "div/mod mutation does not type-check"; return false
  let (okMD, _) ← Verified.validateLowering `Tests.Fixtures.DivMod mutD sigsD
  IO.println s!"{if okMD then "FAIL" else "PASS"} wrong div/mod lowering is rejected"
  return okD && !okMD

def check_twoRecords : IO Bool := do
  -- #92: two record parameters with enum fields (split in every goal)
  let envT ← Verification.loadEnv #[`Tests.Fixtures.TwoRecords, `DomainC]
  let nsT := [``TwoRec.step, ``TwoRec.total]
  let (resT, _, _) ← (Frontend.lowerDeclsWithSigs nsT).toIO ctx { env := envT }
  let .ok (defsT, sigsT) := resT | IO.eprintln "TwoRecords lowering failed"; return false
  let (okT, msgsT) ← Verified.validateLowering `Tests.Fixtures.TwoRecords defsT sigsT
  IO.println s!"{if okT then "PASS" else "FAIL"} two-record lowering validates {msgsT.take 2}"
  -- mutation: step returns its input state on every command
  let mutTU := defsT.map fun d =>
    if d.id == "TwoRec.step" then { d.erase with body := .ok (.enum "TwoRec.Err" ["already", "notOn"]) (.fst (.var 0)) } else d.erase
  let .ok mutT := IR.checkModule mutTU | IO.eprintln "two-record mutation does not type-check"; return false
  let (okMT, _) ← Verified.validateLowering `Tests.Fixtures.TwoRecords mutT sigsT
  IO.println s!"{if okMT then "FAIL" else "PASS"} wrong two-record lowering is rejected"
  return okT && !okMT

def check_manyEnums : IO Bool := do
  -- #95: many enum cases stay within the default heartbeat budget
  let envE ← Verification.loadEnv #[`Tests.Fixtures.ManyEnums, `DomainC]
  let (resE, _, _) ← (Frontend.lowerDeclsWithSigs [``ManyEnums.decide]).toIO ctx { env := envE }
  let .ok (defsE, sigsE) := resE | IO.eprintln "ManyEnums lowering failed"; return false
  let (okE, msgsE) ← Verified.validateLowering `Tests.Fixtures.ManyEnums defsE sigsE
  IO.println s!"{if okE then "PASS" else "FAIL"} many-enum lowering validates {msgsE.take 1}"
  return okE

def check_variants : IO Bool := do
  -- #82: variants and pattern matching
  let envV ← Verification.loadEnv #[`Tests.Fixtures.Variants, `DomainC]
  let nsV := [``VariantFix.apply, ``VariantFix.emit, ``VariantFix.proRevenue]
  let (resV, _, _) ← (Frontend.lowerDeclsWithSigs nsV).toIO ctx { env := envV }
  let (defsV, sigsV) ← match resV with
    | .ok r => pure r
    | .error d => IO.eprintln s!"Variants lowering failed: {d.render}"; return false
  let (okV, msgsV) ← Verified.validateLowering `Tests.Fixtures.Variants defsV sigsV
  IO.println s!"{if okV then "PASS" else "FAIL"} variant lowering validates {msgsV.take 2}"
  -- mutation: apply ignores the event
  let mutVU := defsV.map fun d =>
    if d.id == "VariantFix.apply" then { d.erase with body := .fst (.var 0) } else d.erase
  let .ok mutV := IR.checkModule mutVU | IO.eprintln "variant mutation does not type-check"; return false
  let (okMV, _) ← Verified.validateLowering `Tests.Fixtures.Variants mutV sigsV
  IO.println s!"{if okMV then "FAIL" else "PASS"} wrong variant lowering is rejected"
  return okV && !okMV

def check_options : IO Bool := do
  -- #110: pattern matching on Option
  let envO ← Verification.loadEnv #[`Tests.Fixtures.Options, `DomainC]
  let nsO := [``OptionFix.pick, ``OptionFix.qtyOf, ``OptionFix.largeQty, ``OptionFix.need]
  let (resO, _, _) ← (Frontend.lowerDeclsWithSigs nsO).toIO ctx { env := envO }
  let (defsO, sigsO) ← match resO with
    | .ok r => pure r
    | .error d => IO.eprintln s!"Options lowering failed: {d.render}"; return false
  let (okO, msgsO) ← Verified.validateLowering `Tests.Fixtures.Options defsO sigsO
  IO.println s!"{if okO then "PASS" else "FAIL"} option matching validates {msgsO.take 2}"
  -- mutation: the `none` branch of qtyOf returns 1 instead of 0
  let mutOU := defsO.map fun d =>
    if d.id == "OptionFix.qtyOf" then
      match d.erase.body with
      | .caseOption o _ sm => { d.erase with body := .caseOption o (.litNat 1) sm }
      | b => { d.erase with body := b }
    else d.erase
  let .ok mutO := IR.checkModule mutOU | IO.eprintln "option mutation does not type-check"; return false
  let mutChanged := (mutOU.find? (·.id == "OptionFix.qtyOf")).any fun d => match d.body with | .caseOption _ (.litNat 1) _ => true | _ => false
  unless mutChanged do IO.eprintln "option mutation did not apply (qtyOf body shape changed)"; return false
  let (okMO, _) ← Verified.validateLowering `Tests.Fixtures.Options mutO sigsO
  IO.println s!"{if okMO then "FAIL" else "PASS"} wrong option lowering is rejected"
  -- mutation in a callee of Options (`pick` returns its second item first)
  let mutPU := defsO.map fun d =>
    if d.id == "OptionFix.pick" then
      match d.erase.body with
      | .ite c t (.ite c2 t2 f2) => { d.erase with body := .ite c2 t2 (.ite c t f2) }
      | b => { d.erase with body := b }
    else d.erase
  unless (mutPU.zip (defsO.map (·.erase))).any (fun ((a : IR.UDef), (b : IR.UDef)) => a.id == "OptionFix.pick" && !(a.body == b.body)) do
    IO.eprintln "callee mutation did not apply (pick body shape changed)"; return false
  let .ok mutP := IR.checkModule mutPU | IO.eprintln "callee mutation does not type-check"; return false
  let (okMP, _) ← Verified.validateLowering `Tests.Fixtures.Options mutP sigsO
  IO.println s!"{if okMP then "FAIL" else "PASS"} wrong callee lowering is rejected"
  return okO && !okMO && !okMP

def check_listOps : IO Bool := do
  -- #111: list operations desugared to foldl
  let envL ← Verification.loadEnv #[`Tests.Fixtures.ListOps, `DomainC]
  let nsL := [``ListOpsFix.bump, ``ListOpsFix.drop, ``ListOpsFix.has, ``ListOpsFix.allPositive,
              ``ListOpsFix.lookup, ``ListOpsFix.add, ``ListOpsFix.qtys]
  let (resL, _, _) ← (Frontend.lowerDeclsWithSigs nsL).toIO ctx { env := envL }
  let (defsL, sigsL) ← match resL with
    | .ok r => pure r
    | .error d => IO.eprintln s!"ListOps lowering failed: {d.render}"; return false
  let (okL, msgsL) ← Verified.validateLowering `Tests.Fixtures.ListOps defsL sigsL
  IO.println s!"{if okL then "PASS" else "FAIL"} list operations validate {msgsL.take 3}"
  -- mutation: `has` starts from true (any of [] would be true)
  let mutLU := defsL.map fun d =>
    if d.id == "ListOpsFix.has" then
      match d.erase.body with
      | .foldl st _ xs => { d.erase with body := .foldl st (.litBool true) xs }
      | b => { d.erase with body := b }
    else d.erase
  unless (mutLU.find? (·.id == "ListOpsFix.has")).any (fun d => match d.body with | .foldl _ (.litBool true) _ => true | _ => false) do
    IO.eprintln "list mutation did not apply (has body shape changed)"; return false
  let .ok mutL := IR.checkModule mutLU | IO.eprintln "list mutation does not type-check"; return false
  let (okML, _) ← Verified.validateLowering `Tests.Fixtures.ListOps mutL sigsL
  IO.println s!"{if okML then "FAIL" else "PASS"} wrong list lowering is rejected"
  return okL && !okML

def check_helpers : IO Bool := do
  -- #114: helpers are validated once and used as rewrite rules by callers
  let envH ← Verification.loadEnv #[`Tests.Fixtures.Helpers, `DomainC]
  let nsH := [``HelperFix.initial, ``HelperFix.decide, ``HelperFix.evolve, ``HelperFix.replay]
  let (resH, _, _) ← (Frontend.lowerDeclsWithSigs nsH).toIO ctx { env := envH }
  let (defsH, sigsH) ← match resH with
    | .ok r => pure r
    | .error d => IO.eprintln s!"Helpers lowering failed: {d.render}"; return false
  let (okH, msgsH) ← Verified.validateLowering `Tests.Fixtures.Helpers defsH sigsH
  IO.println s!"{if okH then "PASS" else "FAIL"} definitions calling helpers validate {msgsH.take 2}"
  -- mutation in a helper (callers are unchanged): `get` of an unknown SKU
  -- starts at quantity 1 instead of 0
  let mutHU := defsH.map fun d =>
    if d.id == "HelperFix.get" then
      match d.erase.body with
      | .caseOption o (.wrap t (.pair k (.pair _ h))) sm => { d.erase with body := .caseOption o (.wrap t (.pair k (.pair (.litNat 1) h))) sm }
      | b => { d.erase with body := b }
    else d.erase
  unless (mutHU.zip (defsH.map (·.erase))).any (fun ((a : IR.UDef), (b : IR.UDef)) => a.id == "HelperFix.get" && !(a.body == b.body)) do
    IO.eprintln s!"helper mutation did not apply (get body shape changed): {(defsH.find? (·.id == "HelperFix.get")).map (fun d => repr d.erase.body)}"; return false
  let .ok mutH := IR.checkModule mutHU | IO.eprintln "helper mutation does not type-check"; return false
  let (okMH, _) ← Verified.validateLowering `Tests.Fixtures.Helpers mutH sigsH
  IO.println s!"{if okMH then "FAIL" else "PASS"} wrong helper lowering is rejected"
  return okH && !okMH

def check_singleField : IO Bool := do
  -- #127: records with a single field
  let envS ← Verification.loadEnv #[`Tests.Fixtures.SingleField, `DomainC]
  let nsS := [``SingleFieldFix.add, ``SingleFieldFix.total, ``SingleFieldFix.bump, ``SingleFieldFix.unwrapAdd]
  let (resS, _, _) ← (Frontend.lowerDeclsWithSigs nsS).toIO ctx { env := envS }
  let (defsS, sigsS) ← match resS with
    | .ok r => pure r
    | .error d => IO.eprintln s!"SingleField lowering failed: {d.render}"; return false
  let (okS, msgsS) ← Verified.validateLowering `Tests.Fixtures.SingleField defsS sigsS
  IO.println s!"{if okS then "PASS" else "FAIL"} single-field records validate {msgsS.take 2}"
  -- mutation: bump adds 2
  let mutSU := defsS.map fun d =>
    if d.id == "SingleFieldFix.bump" then
      match d.erase.body with
      | .wrap t (.bin op x (.litNat 1)) => { d.erase with body := .wrap t (.bin op x (.litNat 2)) }
      | b => { d.erase with body := b }
    else d.erase
  unless (mutSU.zip (defsS.map (·.erase))).any (fun ((a : IR.UDef), (b : IR.UDef)) => a.id == "SingleFieldFix.bump" && !(a.body == b.body)) do
    IO.eprintln s!"single-field mutation did not apply: {(defsS.find? (·.id == "SingleFieldFix.bump")).map (fun d => repr d.erase.body)}"; return false
  let .ok mutS := IR.checkModule mutSU | IO.eprintln "single-field mutation does not type-check"; return false
  let (okMS, _) ← Verified.validateLowering `Tests.Fixtures.SingleField mutS sigsS
  IO.println s!"{if okMS then "FAIL" else "PASS"} wrong single-field lowering is rejected"
  return okS && !okMS

/-- Swap the branches of the first `if` on an enum comparison (#146 mutation). -/
partial def swapEnumIte : IR.UExpr → Option IR.UExpr
  | .ite c@(.enumEq _ _) t f => some (.ite c f t)
  | .ite c t f => (swapEnumIte c).map (.ite · t f) <|> (swapEnumIte t).map (.ite c · f) <|> (swapEnumIte f).map (.ite c t ·)
  | .let_ e b => (swapEnumIte e).map (.let_ · b) <|> (swapEnumIte b).map (.let_ e ·)
  | .caseOption o n sm => (swapEnumIte o).map (.caseOption · n sm) <|> (swapEnumIte n).map (.caseOption o · sm) <|> (swapEnumIte sm).map (.caseOption o n ·)
  | .wrap t x => (swapEnumIte x).map (.wrap t ·)
  | _ => none

def check_enumWildcard : IO Bool := do
  -- #146: wildcard match on an enum field of a record found by a lookup
  let envW ← Verification.loadEnv #[`Tests.Fixtures.EnumWildcard, `DomainC]
  let nsW := [``EnumWildcardFix.find, ``EnumWildcardFix.pick]
  let (resW, _, _) ← (Frontend.lowerDeclsWithSigs nsW).toIO ctx { env := envW }
  let (defsW, sigsW) ← match resW with
    | .ok r => pure r
    | .error d => IO.eprintln s!"EnumWildcard lowering failed: {d.render}"; return false
  let (okW, msgsW) ← Verified.validateLowering `Tests.Fixtures.EnumWildcard defsW sigsW
  IO.println s!"{if okW then "PASS" else "FAIL"} enum wildcard match on a looked-up record validates {msgsW.take 2}"
  -- mutation: the matching branch and the wildcard branch swapped
  let mutU := defsW.map fun d =>
    if d.id == "EnumWildcardFix.pick" then { d.erase with body := (swapEnumIte d.erase.body).getD d.erase.body } else d.erase
  unless (mutU.zip (defsW.map (·.erase))).any (fun ((a : IR.UDef), (b : IR.UDef)) => a.id == "EnumWildcardFix.pick" && !(a.body == b.body)) do
    IO.eprintln s!"enum-wildcard mutation did not apply: {(defsW.find? (·.id == "EnumWildcardFix.pick")).map (fun d => repr d.erase.body)}"; return false
  let .ok mutW := IR.checkModule mutU | IO.eprintln "enum-wildcard mutation does not type-check"; return false
  let (okMW, _) ← Verified.validateLowering `Tests.Fixtures.EnumWildcard mutW sigsW
  IO.println s!"{if okMW then "FAIL" else "PASS"} swapped enum-wildcard branches are rejected"
  return okW && !okMW

/-- Every check: genuine lowering validates and every mutation is rejected.
#130: `scripts/check.sh` runs each in its own process (memory is not
reclaimed between environments within one process). -/
def checks : List (String × IO Bool) := [
  ("account", check_account),
  ("bank", check_bank),
  ("divmod", check_divmod),
  ("twoRecords", check_twoRecords),
  ("manyEnums", check_manyEnums),
  ("variants", check_variants),
  ("options", check_options),
  ("listOps", check_listOps),
  ("helpers", check_helpers),
  ("singleField", check_singleField),
  ("enumWildcard", check_enumWildcard)
]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] =>
    for (n, _) in checks do IO.println n
    return 0
  | [] =>
    let mut ok := true
    for (_, c) in checks do ok := (← c) && ok
    return if ok then 0 else 1
  | [name] =>
    match checks.find? (·.1 == name) with
    | some (_, c) => return if (← c) then 0 else 1
    | none => IO.eprintln s!"unknown check '{name}' (see --list)"; return 2
  | _ => IO.eprintln "usage: tv-selftest [--list | NAME]"; return 2
