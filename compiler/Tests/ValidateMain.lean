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
import Tests.Fixtures.EnumArgUpdate
import Tests.Fixtures.RecordEnumArg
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

/-- Rewrite the first subexpression `f` changes (pre-order); none if none. -/
partial def rewriteFirst (f : IR.UExpr → Option IR.UExpr) (e : IR.UExpr) : Option IR.UExpr :=
  (f e) <|> match e with
  | .enumEq a b => (rewriteFirst f a).map (.enumEq · b) <|> (rewriteFirst f b).map (.enumEq a ·)
  | .let_ a b => (rewriteFirst f a).map (.let_ · b) <|> (rewriteFirst f b).map (.let_ a ·)
  | .ite c t e => (rewriteFirst f c).map (.ite · t e) <|> (rewriteFirst f t).map (.ite c · e) <|> (rewriteFirst f e).map (.ite c t ·)
  | .bin o a b => (rewriteFirst f a).map (.bin o · b) <|> (rewriteFirst f b).map (.bin o a ·)
  | .un o a => (rewriteFirst f a).map (.un o ·)
  | .pair a b => (rewriteFirst f a).map (.pair · b) <|> (rewriteFirst f b).map (.pair a ·)
  | .fst a => (rewriteFirst f a).map .fst
  | .snd a => (rewriteFirst f a).map .snd
  | .inl t a => (rewriteFirst f a).map (.inl t ·)
  | .inr t a => (rewriteFirst f a).map (.inr t ·)
  | .caseSum a l r => (rewriteFirst f a).map (.caseSum · l r) <|> (rewriteFirst f l).map (.caseSum a · r) <|> (rewriteFirst f r).map (.caseSum a l ·)
  | .some a => (rewriteFirst f a).map .some
  | .caseOption o n sm => (rewriteFirst f o).map (.caseOption · n sm) <|> (rewriteFirst f n).map (.caseOption o · sm) <|> (rewriteFirst f sm).map (.caseOption o n ·)
  | .ok t a => (rewriteFirst f a).map (.ok t ·)
  | .err t a => (rewriteFirst f a).map (.err t ·)
  | .caseResult r a b => (rewriteFirst f r).map (.caseResult · a b) <|> (rewriteFirst f a).map (.caseResult r · b) <|> (rewriteFirst f b).map (.caseResult r a ·)
  | .cons x xs => (rewriteFirst f x).map (.cons · xs) <|> (rewriteFirst f xs).map (.cons x ·)
  | .foldl st i xs => (rewriteFirst f st).map (.foldl · i xs) <|> (rewriteFirst f i).map (.foldl st · xs) <|> (rewriteFirst f xs).map (.foldl st i ·)
  | .wrap t a => (rewriteFirst f a).map (.wrap t ·)
  | .unwrap a => (rewriteFirst f a).map .unwrap
  | .callRef n a => (rewriteFirst f a).map (.callRef n ·)
  | _ => none

def check_enumArgUpdate : IO Bool := do
  -- #173: an enum constant passed to a helper; two fields updated under an `if` in `map`
  let envA ← Verification.loadEnv #[`Tests.Fixtures.EnumArgUpdate, `DomainC]
  let nsA := [``EnumArgUpdateFix.setSt, ``EnumArgUpdateFix.evolve]
  let (resA, _, _) ← (Frontend.lowerDeclsWithSigs nsA).toIO ctx { env := envA }
  let (defsA, sigsA) ← match resA with
    | .ok r => pure r
    | .error d => IO.eprintln s!"EnumArgUpdate lowering failed: {d.render}"; return false
  let (okA, msgsA) ← Verified.validateLowering `Tests.Fixtures.EnumArgUpdate defsA sigsA
  IO.println s!"{if okA then "PASS" else "FAIL"} enum argument to a helper and a two-field update validate {msgsA.take 2}"
  let mutate (what : String) (f : IR.UExpr → Option IR.UExpr) : IO Bool := do
    let mutU := defsA.map fun d =>
      if d.id == "EnumArgUpdateFix.evolve" then { d.erase with body := (rewriteFirst f d.erase.body).getD d.erase.body } else d.erase
    unless (mutU.zip (defsA.map (·.erase))).any (fun ((a : IR.UDef), (b : IR.UDef)) => a.id == "EnumArgUpdateFix.evolve" && !(a.body == b.body)) do
      IO.eprintln s!"{what} mutation did not apply"; return false
    let .ok mutA := IR.checkModule mutU | IO.eprintln s!"{what} mutation does not type-check"; return false
    let (okM, msgsM) ← Verified.validateLowering `Tests.Fixtures.EnumArgUpdate mutA sigsA
    -- #175: the message names the Lean definition that failed
    let named := msgsM.head? == some "failed for EnumArgUpdateFix.evolve"
    -- the Lean errors (unsolved goals) reach the messages, not only the
    -- audit's verdict (#184: the file is elaborated chunk by chunk)
    let elabErr := msgsM.any fun m => (m.splitOn "error:").length > 1
    IO.println s!"{if okM || !named || !elabErr then "FAIL" else "PASS"} {what} is rejected (named: {msgsM.head?}, elaboration error reported: {elabErr})"
    return !okM && named && elabErr
  -- mutation 1: `toB` passes `.c` instead of `.b` to the helper
  let m1 ← mutate "a wrong enum constant passed to the helper" fun
    | .enumLit t 1 => some (.enumLit t 2)
    | _ => none
  -- mutation 2: `take` adds instead of subtracting (first nat.sub)
  let m2 ← mutate "an added instead of subtracted field" fun
    | .bin "nat.sub" a b => some (.bin "nat.add" a b)
    | _ => none
  return okA && m1 && m2

def check_recordEnumArg : IO Bool := do
  -- #179: a record literal with an enum constant passed to a helper
  let envR ← Verification.loadEnv #[`Tests.Fixtures.RecordEnumArg, `DomainC]
  let nsR := [``RecordEnumArgFix.score, ``RecordEnumArgFix.useRec, ``RecordEnumArgFix.opt, ``RecordEnumArgFix.useOpt,
              ``RecordEnumArgFix.lst, ``RecordEnumArgFix.useLst]
  let (resR, _, _) ← (Frontend.lowerDeclsWithSigs nsR).toIO ctx { env := envR }
  let (defsR, sigsR) ← match resR with
    | .ok r => pure r
    | .error d => IO.eprintln s!"RecordEnumArg lowering failed: {d.render}"; return false
  let (okR, msgsR) ← Verified.validateLowering `Tests.Fixtures.RecordEnumArg defsR sigsR
  IO.println s!"{if okR then "PASS" else "FAIL"} record / option / list literals with enum constants passed to helpers validate {msgsR.take 2}"
  -- mutation: the record literal carries `.b` instead of `.a`
  let mutU := defsR.map fun d =>
    if d.id == "RecordEnumArgFix.useRec" then
      { d.erase with body := (rewriteFirst (fun | .enumLit t 0 => some (.enumLit t 1) | _ => none) d.erase.body).getD d.erase.body }
    else d.erase
  unless (mutU.zip (defsR.map (·.erase))).any (fun ((a : IR.UDef), (b : IR.UDef)) => a.id == "RecordEnumArgFix.useRec" && !(a.body == b.body)) do
    IO.eprintln "record-enum mutation did not apply"; return false
  let .ok mutR := IR.checkModule mutU | IO.eprintln "record-enum mutation does not type-check"; return false
  let (okM, _) ← Verified.validateLowering `Tests.Fixtures.RecordEnumArg mutR sigsR
  IO.println s!"{if okM then "FAIL" else "PASS"} a wrong enum constant in the record literal is rejected"
  -- mutation: `some .b` becomes `some .a`
  let mutU2 := defsR.map fun d =>
    if d.id == "RecordEnumArgFix.useOpt" then
      { d.erase with body := (rewriteFirst (fun | .enumLit t 1 => some (.enumLit t 0) | _ => none) d.erase.body).getD d.erase.body }
    else d.erase
  unless (mutU2.zip (defsR.map (·.erase))).any (fun ((a : IR.UDef), (b : IR.UDef)) => a.id == "RecordEnumArgFix.useOpt" && !(a.body == b.body)) do
    IO.eprintln "option-enum mutation did not apply"; return false
  let .ok mutR2 := IR.checkModule mutU2 | IO.eprintln "option-enum mutation does not type-check"; return false
  let (okM2, _) ← Verified.validateLowering `Tests.Fixtures.RecordEnumArg mutR2 sigsR
  IO.println s!"{if okM2 then "FAIL" else "PASS"} a wrong enum constant under `some` is rejected"
  return okR && !okM && !okM2

/-- #200: `decide_ok` keeps a step proof working when the decision gains an
unrelated branch and its conditions are reordered, where the `split` /
`rename_i` proof breaks; the proof uses only the standard axioms; and a
branch that cannot be reduced is reported with its command and conditions. -/
def check_decideOk : IO Bool := do
  -- sets the search path to the compiler's build (as the other checks do)
  let _ ← Verification.loadEnv #[`DomainC]
  let head := include_str "Fixtures/DecideOk/Head.txt"
  let base := include_str "Fixtures/DecideOk/Base.txt"
  let mutant := include_str "Fixtures/DecideOk/Mutant.txt"
  let newP := include_str "Fixtures/DecideOk/NewProof.txt"
  let oldP := include_str "Fixtures/DecideOk/OldProof.txt"
  let errs (r : Verification.ElabResult) : IO (List String) :=
    (r.messages.filter (·.severity == .error)).mapM (·.toString)
  let run (decision proof : String) : IO (List String × List String) := do
    let r ← Verification.elabString ((head.replace "BODY" decision.trimRight) ++ proof) "<decide-ok>" `DecideOkTest
    let infos ← (r.messages.filter (·.severity == .information)).mapM (·.toString)
    return (← errs r, infos)
  let mut ok := true
  for (label, decision, proof, wantOk) in [("base, decide_ok", base, newP, true), ("mutant, decide_ok", mutant, newP, true),
      ("base, rename_i", base, oldP, true), ("mutant, rename_i", mutant, oldP, false)] do
    let (es, infos) ← run decision proof
    let good := es.isEmpty == wantOk
    ok := ok && good
    IO.println s!"{if good then "PASS" else "FAIL"} {label}: {if es.isEmpty then "proved" else "breaks"}{if good then "" else s!" {es}"}"
    if wantOk && proof == newP then
      let ax := infos.any (fun m => (m.splitOn "depends on axioms: [propext, Quot.sound]").length > 1)
      ok := ok && ax
      IO.println s!"{if ax then "PASS" else "FAIL"} {label}: standard axioms only {infos}"
  let r ← Verification.elabString (include_str "Fixtures/DecideOk/Stuck.txt") "<decide-ok-stuck>" `DecideOkStuck
  let es ← errs r
  let diag := es.any fun m => (m.splitOn "decide_ok: case 'put'").length > 1 && (m.splitOn "after the conditions [h_zero]").length > 1 && (m.splitOn "_fvar").length == 1
  IO.println s!"{if diag then "PASS" else "FAIL"} an irreducible branch names its command and conditions {es}"
  return ok && diag

/-- #217 (ADR-0043): cached proof terms are used only when the kernel accepts
them, they pass the audit and they state exactly what the validation source
states now. Forged proof files (weakened statement, broken proof, `sorry`,
an axiom, a missing theorem) are rejected. -/
def check_proofCache : IO Bool := do
  let _ ← Verification.loadEnv #[`DomainC]
  let imports := #[`DomainC.Verified.ToIR]
  let hdr := "import DomainC.Verified.ToIR\n\n"
  let defs := "def ir_0 : Nat := 1\n\n"
  let genuine := hdr ++ defs ++ "theorem tv_0 : ir_0 = 1 := by\n  rfl\n\ntheorem e2e_0 : ir_0 + 0 = 1 := by\n  simp [ir_0]\n\ntheorem tvc_0 : ir_0 = 1 := tv_0\n"
  let dir ← IO.FS.createTempDir
  let store (label src : String) : IO System.FilePath := do
    let (r, _) ← Verification.elabChunks [(label, src)] s!"<{label}>" `DomainC.IRValidation
    let errs ← (r.messages.filter (·.severity == .error)).mapM (·.toString)
    unless errs.isEmpty do throw (IO.userError s!"{label}: {errs}")
    let p := dir / s!"{label}.proofs"
    Verified.ProofCache.save r.env p
    return p
  let mut ok := true
  let expect (label : String) (p : System.FilePath) (want : Option String) : IO Bool := do
    let r ← Verified.ProofCache.recheck genuine imports 1 p
    let good := match r, want with
      | .ok _, none => true
      | .error m, some w => (m.splitOn w).length > 1
      | _, _ => false
    let got := match r with | .ok _ => "accepted" | .error m => s!"rejected: {m}"
    IO.println s!"{if good then "PASS" else "FAIL"} {label}: {got}"
    return good
  -- the statement-only source replaces exactly the tactic proofs
  let stmt := Verified.ProofCache.statementSource genuine
  let sOk := (stmt.splitOn "axiom tv_0 : ir_0 = 1\n").length == 2 && (stmt.splitOn "rfl").length == 1
    && (stmt.splitOn "theorem tvc_0 : ir_0 = 1 := tv_0").length == 2 && (stmt.splitOn "def ir_0 : Nat := 1").length == 2
  IO.println s!"{if sOk then "PASS" else "FAIL"} statement source keeps statements, definitions and term proofs"
  ok := ok && sOk
  ok := (← expect "genuine proofs" (← store "genuine" genuine) none) && ok
  -- a weaker claim under the same name
  ok := (← expect "weakened statement" (← store "weak" (hdr ++ defs ++ "theorem tv_0 : True := trivial\n\ntheorem e2e_0 : ir_0 + 0 = 1 := by\n  simp [ir_0]\n\ntheorem tvc_0 : True := tv_0\n")) (some "states something else")) && ok
  -- another value for the IR term
  ok := (← expect "changed definition" (← store "def2" (hdr ++ "def ir_0 : Nat := 2\n\ntheorem tv_0 : ir_0 = 2 := by\n  rfl\n\ntheorem e2e_0 : ir_0 + 0 = 2 := by\n  simp [ir_0]\n\ntheorem tvc_0 : ir_0 = 2 := tv_0\n")) (some "states something else")) && ok
  -- a missing theorem
  ok := (← expect "missing theorem" (← store "missing" (hdr ++ defs ++ "theorem tv_0 : ir_0 = 1 := by\n  rfl\n\ntheorem tvc_0 : ir_0 = 1 := tv_0\n")) (some "missing")) && ok
  -- sorry as the proof (statements match; the audit rejects sorryAx)
  ok := (← expect "sorry proof" (← store "sorry" (hdr ++ defs ++ "theorem tv_0 : ir_0 = 1 := sorry\n\ntheorem e2e_0 : ir_0 + 0 = 1 := by\n  simp [ir_0]\n\ntheorem tvc_0 : ir_0 = 1 := tv_0\n")) (some "sorryAx")) && ok
  -- an axiom in the stored set
  ok := (← expect "axiom" (← store "axiom" (hdr ++ defs ++ "axiom cheat : ir_0 = 1\n\ntheorem tv_0 : ir_0 = 1 := cheat\n\ntheorem e2e_0 : ir_0 + 0 = 1 := by\n  simp [ir_0]\n\ntheorem tvc_0 : ir_0 = 1 := tv_0\n")) (some "not a theorem or definition")) && ok
  -- right statement, wrong proof term: only the kernel can tell
  let gp := dir / "genuine.proofs"
  let (md, _) ← readModuleData gp
  let broken := md.constants.map fun c => match c with
    | .thmInfo v => if v.name == `tv_0 then .thmInfo { v with value := mkConst ``True.intro } else c
    | c => c
  let bp := dir / "broken.proofs"
  saveModuleData bp `DomainC.IRValidationProofsBroken { md with constants := broken }
  ok := (← expect "broken proof term" bp (some "kernel rejected")) && ok
  -- a file that is not a proof file
  let gb := dir / "garbage.proofs"
  IO.FS.writeFile gb "not an olean"
  ok := (← expect "not a proof file" gb (some "failed")) && ok
  IO.FS.removeDirAll dir
  return ok

/-- #231: chunks elaborated without waiting for each other's proofs still
return every error. A failing proof in an early chunk, while later chunks
succeed, is reported and its theorem fails the audit; without the failing
proof there is no error. -/
def check_overlapErrors : IO Bool := do
  let _ ← Verification.loadEnv #[`DomainC]
  let hdr := "import DomainC.Verified.ToIR\nset_option Elab.async true\n\n"
  let slowOk := fun (k : Nat) => s!"theorem ok_{k} : ∀ a b : Nat, a + b = b + a := by\n  intro a b; omega\n\n"
  let run (bad : Bool) : IO (List String × Bool) := do
    let c1 := if bad then "theorem tv_0 : (2 : Nat) + 2 = 5 := by\n  decide\n\n" else "theorem tv_0 : (2 : Nat) + 2 = 4 := by\n  decide\n\n"
    let chunks := [("pre", hdr ++ slowOk 0), ("c1", c1), ("c2", slowOk 2), ("c3", slowOk 3)]
    let (r, ts, _) ← Verification.elabChunksOverlapped chunks "<overlap>" `DomainC.IRValidation
    let errs ← (r.messages.filter (·.severity == .error)).mapM (·.toString)
    let audited := match Verification.auditConst r.env `tv_0 with | .ok _ => true | _ => false
    return (errs ++ (if ts.length == 4 then [] else ["timings"]), audited)
  let (errsBad, auditBad) ← run true
  let (errsGood, auditGood) ← run false
  let ok1 := !errsBad.isEmpty && !auditBad
  let ok2 := errsGood.isEmpty && auditGood
  IO.println s!"{if ok1 then "PASS" else "FAIL"} a failing proof in an early chunk is reported and fails the audit ({errsBad.length} errors)"
  IO.println s!"{if ok2 then "PASS" else "FAIL"} without it there is no error {errsGood.take 1}"
  return ok1 && ok2
/-- #230: writing the long types of the `ir_i` bodies as `abbrev`s changes
no statement. For Bank and the helper fixture (decide and evolve calling helpers, as in reservation), both sources (types
abbreviated, and every type written out) are elaborated: every `ir_i`,
`tv_*`, `e2e_*` and `tvc_*` has the same type, syntactically, and every
`ir_i` the same value once the `irty_k` are unfolded. -/
def check_typeAbbrev : IO Bool := do
  let mut ok := true
  for (mod, ns) in [(`Bank, [``Domain.Bank.decide, ``Domain.Bank.evolve, ``Domain.Bank.replay, ``Domain.Bank.totalDeposited]),
      (`Tests.Fixtures.Helpers, [``HelperFix.initial, ``HelperFix.decide, ``HelperFix.evolve, ``HelperFix.replay])] do
    let env ← Verification.loadEnv #[mod, `DomainC]
    let (res, _, _) ← (Frontend.lowerDeclsWithSigs ns).toIO ctx { env }
    let .ok (defs, sigs) := res | IO.eprintln s!"{mod}: lowering failed"; return false
    let elabSrc (abbreviate : Bool) : IO Environment := do
      let (pre, thms) := Verified.validationParts mod defs sigs abbreviate
      let src := pre ++ "\n".intercalate (thms.map fun (_, a, b) => a ++ b)
      let (r, _) ← Verification.elabChunks [("all", src)] "<typeAbbrev>" `DomainC.IRValidation
      let errs ← (r.messages.filter (·.severity == .error)).mapM (·.toString)
      unless errs.isEmpty do throw (IO.userError s!"{mod} (abbreviate {abbreviate}): {errs.take 2}")
      return r.env
    let eA ← elabSrc true
    let eF ← elabSrc false
    let (preA, _) := Verified.validationParts mod defs sigs true
    let nAbbrev := (preA.splitOn "abbrev irty_").length - 1
    -- unfold the abbreviations (their values write the types out)
    let unfold (e : Expr) : Expr := e.replace fun x => match x with
      | .const n _ => if n.toString.startsWith "irty_" then (eA.find? n).bind (·.value?) else none
      | _ => none
    let names := (List.range defs.length).flatMap fun i =>
      [s!"ir_{i}", s!"tv_{i}", s!"e2e_{i}", s!"tvc_{i}"] ++ (List.range 16).map (s!"tv_{i}_{·}")
    let mut compared := 0
    let mut bad : List String := []
    for n in names do
      match eA.find? (Name.mkSimple n), eF.find? (Name.mkSimple n) with
      | some a, some f =>
        compared := compared + 1
        unless a.type == f.type do bad := bad ++ [s!"{n} (type)"]
        if n.startsWith "ir_" then
          unless (a.value?.map unfold) == f.value? do bad := bad ++ [s!"{n} (value)"]
      | none, none => pure ()
      | _, _ => bad := bad ++ [s!"{n} (only one side)"]
    let good := bad.isEmpty && nAbbrev > 0 && compared ≥ 4 * defs.length
    IO.println s!"{if good then "PASS" else "FAIL"} {mod}: {nAbbrev} type abbreviations, {compared} declarations compared, same statements {bad.take 3}"
    ok := ok && good
  return ok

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
  ("enumWildcard", check_enumWildcard),
  ("enumArgUpdate", check_enumArgUpdate),
  ("recordEnumArg", check_recordEnumArg),
  ("decideOk", check_decideOk),
  ("proofCache", check_proofCache),
  ("typeAbbrev", check_typeAbbrev),
  ("overlapErrors", check_overlapErrors)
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
