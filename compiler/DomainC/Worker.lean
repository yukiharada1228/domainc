import DomainC.Model.Spec
import DomainC.Sha256
import DomainC.Verification.Audit
import DomainC.Verification.Elab
import DomainC.Verification.Extract
import DomainC.Verification.Gate
import DomainC.Model.Decider
import DomainC.Model.DataDecider
import DomainC.Model.Runtime
import DomainC.Model.SagaRuntime
import DomainC.Explore.BFS
import DomainC.Explore.Abstract
import DomainC.TestGen
import DomainC.Verified.Print
import DomainC.Verified.Validate
import DomainC.Verified.ProofCache
import DomainC.Backend.Native
import DomainC.Backend.GoIR
import DomainC.Backend.RustIR
import DomainC.Backend.PythonIR
import DomainC.Backend.CleanArch
import DomainC.Backend.SagaArch
import DomainC.RuntimeGen
import DomainC.SagaGen
import DomainC.Backend.TypeScript
import DomainC.Graph.Mermaid
import DomainC.Protocol.V1
import DomainC.Frontend.Lower
import DomainC.Backend.IRTypeScript
import DomainC.IR.Value
/-!
# domainc worker logic (parameterised by the registry)

Reads one protocol-v1 request from stdin and writes exactly one JSON line to
stdout. Logs go to stderr. All business semantics, proof checking and code
generation live here (Lean); the Go CLI only transports and publishes.
-/
namespace DomainC.Worker
open Lean DomainC DomainC.Protocol

/-- A registered entry point. Business-safety obligations are *theorem
constants*: the worker audits each and reports its kernel-checked type, so an
obligation can never be backed by an unrelated proof under a misleading id. -/
structure Entry where
  name : String
  /-- Module whose `.olean` holds the constants below. -/
  module : Name
  /-- Optional finite state machine: the registered `DomainC.Spec` constant.
  Its data is extracted from the audited environment by reduction (#46). -/
  machine : Option Name := none
  /-- Required business-safety theorems (all must exist and pass the audit). -/
  safety : List Name
  fileStem : String
  /-- Source file (relative to the compiler directory) for `verify`. -/
  source : Option String := none
  /-- Optional Boolean invariant checker for exploration (`State → Bool`).
  Exploration is bounded model checking, not a proof. -/
  invariantCheck : Option Name := none
  /-- Event-sourced entries: the `DeciderSystem` constant (ES Epic). Adds
  the generic Decider theorems as required obligations. -/
  decider : Option Name := none
  /-- Data deciders (ES Epic E06–E08): adds the generic `DataDecider`
  theorems (replay composition, replay safety, projections, upcasting). -/
  dataDecider : Bool := false
  /-- ADR-0067: the entry is a saga. Adds the theorems of the model of driving
  a saga (`runtime.saga.*`); its module must import `DomainC.Model.SagaRuntime`. -/
  saga : Bool := false
  /-- ADR-0067: the saga's obligations, with their ids: `saga.terminates`,
  `saga.compensates` and at least one `saga.compensation_accepted.<name>`
  (one per participant and compensated command) are required for a saga;
  `saga.net_effect.<name>` are optional. -/
  sagaObligations : List (String × Name) := []
  /-- Abstract state graph (D21): (abstraction, decide, evolve) IR
  definitions; the graph is built from observed sample transitions. -/
  abstraction : Option (Name × Name × Name) := none
  /-- Optional Bool predicate restricting the sampled states (e.g. the
  invariant's Bool view). -/
  abstractDomain : Option Name := none
  /-- Event schema versions, oldest first (E07). Version = position + 1. -/
  eventSchemas : List Name := []
  /-- Upcast compatibility theorems between consecutive versions (each must
  be proved; one per adjacent pair). -/
  upcasts : List Name := []
  /-- ADR-0062: upcast validity theorems, one per upcast (optional): a valid
  history of version i, upcast, is a valid history of version i+1
  (`DataDecider.upcast_valid`). Without them a warning is given. -/
  upcastValidity : List Name := []
  /-- ADR-0065: the event schema (1 to the decider's) of the events stored
  without one (`legacy_event_schema`); `none`: not declared. -/
  legacyEventSchema : Option Nat := none
  /-- Pure-logic definitions to lower to IR (allow-list frontend, D08). -/
  irDecls : List Name := []
  /-- Read models (ADR-0048): (name, initial, apply) with `initial : R` and
  `apply : R → Event → R`, both among `irDecls`. Used by `--arch clean`. -/
  projections : List (String × Name × Name) := []
  /-- Queries (ADR-0048): (read model name, function) with the read model as
  the function's first parameter; the function is among `irDecls`. -/
  queries : List (String × Name) := []
  /-- Project-side entries (#83): the project root that `source` is relative
  to. `none` for the entries of compiler/Registry.lean. -/
  projectRoot : Option System.FilePath := none

/-- Guidance for commands that need a finite state machine (#85): say what
kind of entry this is and what to register or run instead. -/
def noMachineMsg (e : Entry) (cmd : String) : String :=
  let base := s!"'{cmd}' needs a finite state machine, but entry '{e.name}'"
  if e.dataDecider then
    match e.abstraction with
    | some _ =>
      s!"{base} is a data decider (state space not finite). Use `domainc graph --entry {e.name} --abstract` " ++
      "(observed transitions of the registered abstraction; no reachability claim) and `domainc testgen` for fixtures."
    | none =>
      s!"{base} is a data decider (state space not finite) without an abstraction. Register " ++
      "`abstraction := some (``absState, ``decide, ``evolve)` (a map to a finite enum, plus optional " ++
      "`abstractDomain`) in compiler/Registry.lean to use `domainc graph --abstract` (see Domain.Bank); " ++
      "`domainc testgen` works without it."
  else if e.irDecls.isEmpty then
    s!"{base} registers no machine. Register `machine := some ``spec` (a DomainC.Spec) or a Decider."
  else
    s!"{base} has only pure functions (irDecls). Use `domainc generate` and `domainc testgen`; " ++
    "for state exploration register `machine := some ``spec` or a Decider."

/-- Library theorems (proved once for *every* machine) that the emitted
table relies on; reported as `generic.*`, not as entry-specific facts. The
trivial `step ↔ Transition` equivalence of P1 is not listed. -/
def genericObligations : List (String × Name) := [
  ("generic.determinism", ``DomainC.Machine.transition_deterministic),
  ("generic.table_sound", ``DomainC.Machine.table_sound),
  ("generic.table_complete", ``DomainC.Machine.table_complete)]

/-- ADR-0049: theorems about the model of the procedure `--arch clean`
generates (`DomainC.Runtime`), proved once for every decider. Reported with a
clean-architecture output; they are about the model, not about the emitted
text. The second list applies when read models are registered. -/
def runtimeObligations : List (String × Name) := [
  ("runtime.model.reachable_inv", ``DomainC.Runtime.reachable_inv),
  ("runtime.model.reachable_safe", ``DomainC.Runtime.reachable_safe),
  ("runtime.model.stream_prefix", ``DomainC.Runtime.Step.stream_prefix),
  ("runtime.model.append_decided_on_stream", ``DomainC.Runtime.append_decided_on_stream),
  -- ADR-0051: with crashes and a lost read model
  ("runtime.model.freachable_inv", ``DomainC.Runtime.freachable_inv),
  ("runtime.model.freachable_safe", ``DomainC.Runtime.freachable_safe),
  ("runtime.model.fault_keeps_stream", ``DomainC.Runtime.Fault.stream_eq),
  -- ADR-0052: command ids
  ("runtime.model.resent_command_applies_twice", ``DomainC.Runtime.resent_command_applies_twice),
  ("runtime.model.resent_command_with_id_applies_once", ``DomainC.Runtime.resent_command_with_id_applies_once),
  ("runtime.model.applied_at_most_once", ``DomainC.Runtime.applied_at_most_once),
  ("runtime.model.stream_is_log", ``DomainC.Runtime.stream_is_log),
  ("runtime.model.result_stable", ``DomainC.Runtime.IStep.result_stable),
  ("runtime.model.ireachable_freachable", ``DomainC.Runtime.ireachable_freachable),
  -- ADR-0054: what the atomicity of the append is worth
  ("runtime.model.torn_append_breaks_invariants", ``DomainC.Runtime.torn_append_breaks_invariants)]

def runtimeReadModelObligations : List (String × Name) := [
  ("runtime.model.read_model_is_projection", ``DomainC.Runtime.read_model_is_projection),
  ("runtime.model.read_model_history_valid", ``DomainC.Runtime.read_model_history_valid),
  ("runtime.model.read_model_current", ``DomainC.Runtime.read_model_current),
  ("runtime.model.rm_position_mono", ``DomainC.Runtime.Step.rm_position_mono),
  ("runtime.model.catch_up", ``DomainC.Runtime.catch_up),
  ("runtime.model.freachable_read_model", ``DomainC.Runtime.freachable_read_model),
  ("runtime.model.recover", ``DomainC.Runtime.recover),
  -- ADR-0053: several read models, notifications in any order
  ("runtime.model.mreachable_view", ``DomainC.Runtime.mreachable_view),
  ("runtime.model.mreachable_read_model", ``DomainC.Runtime.mreachable_read_model),
  ("runtime.model.read_models_consistent", ``DomainC.Runtime.read_models_consistent),
  ("runtime.model.receive_is_apply", ``DomainC.Runtime.receive_is_apply),
  ("runtime.model.mcatch_up", ``DomainC.Runtime.mcatch_up),
  ("runtime.model.dispatch_all", ``DomainC.Runtime.dispatch_all),
  ("runtime.model.blind_delivery_counts_twice", ``DomainC.Runtime.blind_delivery_counts_twice),
  -- ADR-0054: a damaged read model store
  ("runtime.model.creachable_safe", ``DomainC.Runtime.creachable_safe),
  ("runtime.model.corrupt_position_defeats_catch_up", ``DomainC.Runtime.corrupt_position_defeats_catch_up),
  ("runtime.model.scrub_recovers", ``DomainC.Runtime.scrub_recovers),
  -- ADR-0058: rebuilding a read model
  ("runtime.model.rebuild_recovers", ``DomainC.Runtime.rebuild_recovers),
  ("runtime.model.rebuild_restores_inv", ``DomainC.Runtime.rebuild_restores_inv),
  ("runtime.model.rebuild_creachable", ``DomainC.Runtime.rebuild_creachable),
  -- ADR-0059: generations
  ("runtime.model.stale_save_refused", ``DomainC.Runtime.stale_save_refused),
  ("runtime.model.rebuild_live_inv", ``DomainC.Runtime.rebuild_liveInv),
  ("runtime.model.live_inv_preserved", ``DomainC.Runtime.FStep.liveInv),
  ("runtime.model.discard_then_any_steps", ``DomainC.Runtime.discard_then_any_steps),
  ("runtime.model.live_read_model", ``DomainC.Runtime.LiveInv.read_model),
  ("runtime.model.live_catch_up", ``DomainC.Runtime.LiveInv.catch_up),
  ("runtime.model.damaged_snapshot_refused_after_rebuild", ``DomainC.Runtime.damaged_snapshot_refused_after_rebuild),
  ("runtime.model.same_generation_admits_damaged_snapshot", ``DomainC.Runtime.same_generation_admits_damaged_snapshot)]

/-- ADR-0067 stage 2: theorems about the model of driving a saga
(`DomainC.Runtime`, `SagaRuntime.lean`), proved once for every saga and its
participants. Audited for entries with `saga := true`; they are about the
model, not about the generated layers (those are checked against traces of
the model, stage 3d). -/
def runtimeSagaObligations : List (String × Name) := [
  ("runtime.saga.participant_safe", ``DomainC.Runtime.saga_participant_safe),
  ("runtime.saga.command_once", ``DomainC.Runtime.saga_command_once),
  ("runtime.saga.commands_from_spec", ``DomainC.Runtime.saga_commands_from_spec),
  ("runtime.saga.input_once", ``DomainC.Runtime.saga_input_once),
  ("runtime.saga.state_is_fold", ``DomainC.Runtime.saga_state_is_fold),
  ("runtime.saga.log_reachable", ``DomainC.Runtime.saga_log_reachable),
  ("runtime.saga.compensates_stored", ``DomainC.Runtime.saga_compensates_stored),
  ("runtime.saga.replies_truthful", ``DomainC.Runtime.saga_replies_truthful),
  ("runtime.saga.catch_up", ``DomainC.Runtime.saga_catch_up),
  ("runtime.saga.refusal_not_stable", ``DomainC.Runtime.refusal_not_stable),
  -- stage 3d: the model as a function, whose runs are the traces of `testgen --runtime`
  ("runtime.saga.exec_sound", ``DomainC.Runtime.sexec_sound),
  ("runtime.saga.exec_reachable", ``DomainC.Runtime.sexecAll_reachable)]

def errResp (id : String) (st : Status) (code msg : String) (ob : Option String := none) : Response :=
  { id, status := st, diagnostics := #[{ code, message := msg, obligationId := ob }] }

/-- Library theorems of the Decider form (ES Epic E04), proved once for
every decider system. -/
def deciderObligations : List (String × Name) := [
  ("generic.decider.decide_consistent", ``DomainC.DeciderSystem.decide_consistent),
  ("generic.decider.step_eq_fold", ``DomainC.DeciderSystem.step_eq_fold),
  ("generic.decider.replay_append", ``DomainC.DeciderSystem.replay_append),
  ("generic.decider.replay_safe", ``DomainC.DeciderSystem.replay_safe),
  ("generic.decider.valid_snoc_step", ``DomainC.DeciderSystem.valid_snoc_step),
  ("generic.decider.toMachine_step", ``DomainC.DeciderSystem.toMachine_step)]

def dataDeciderObligations : List (String × Name) := [
  ("generic.dataDecider.replay_append", ``DomainC.DataDecider.replay_append),
  ("generic.dataDecider.replay_safe", ``DomainC.DataDecider.replay_safe),
  ("generic.dataDecider.projection_run_append", ``DomainC.DataDecider.Projection.run_append),
  ("generic.dataDecider.upcast_replay", ``DomainC.DataDecider.upcast_replay)]

/-- Named-theorem obligations (spec fields are audited separately). -/
def obligationChecks (e : Entry) : List (String × Name) :=
  e.sagaObligations ++
  e.safety.map (fun n => ("safety." ++ n.toString, n)) ++
  (if e.machine.isSome then genericObligations else []) ++
  (if e.decider.isSome then deciderObligations else []) ++
  (if e.dataDecider then dataDeciderObligations else []) ++
  (if e.saga then runtimeSagaObligations else []) ++
  e.upcasts.map (fun n => ("schema.upcast." ++ n.toString, n)) ++
  (if e.upcastValidity.isEmpty then [] else
    [("generic.dataDecider.upcast_valid", ``DomainC.DataDecider.upcast_valid),
     ("generic.dataDecider.upcast_safe", ``DomainC.DataDecider.upcast_safe)]) ++
  e.upcastValidity.map (fun n => ("schema.upcastValid." ++ n.toString, n))

/-- The `(α, β, f)` of every `List.map f` (with `f : α → β` a constant, up to
eta) in an expression. -/
partial def listMapFns (e : Expr) : List (Name × Name × Name) :=
  let here : List (Name × Name × Name) :=
    match e.getAppFn, e.getAppArgs with
    | .const ``List.map _, args =>
      if args.size ≥ 3 then
        match args[0]!.constName?, args[1]!.constName?, args[2]!.eta.constName? with
        | some a, some b, some f => [(a, b, f)]
        | _, _, _ => []
      else []
    | _, _ => []
  here ++ match e with
    | .app f a => listMapFns f ++ listMapFns a
    | .lam _ t b _ | .forallE _ t b _ => listMapFns t ++ listMapFns b
    | .letE _ t v b _ => listMapFns t ++ listMapFns v ++ listMapFns b
    | .mdata _ b | .proj _ _ b => listMapFns b
    | _ => []

/-- ADR-0067: what a saga must prove, by obligation id. -/
def sagaObligationProblem (e : Entry) : Option String :=
  let ids := e.sagaObligations.map (·.1)
  let missing := ["saga.terminates", "saga.compensates"].filter (!ids.contains ·) ++
    (if ids.any (·.startsWith "saga.compensation_accepted.") then [] else ["saga.compensation_accepted.<name>"])
  let unknown := ids.filter fun i => !(["saga.terminates", "saga.compensates"].contains i ||
    i.startsWith "saga.compensation_accepted." || i.startsWith "saga.net_effect.")
  if !e.saga && !ids.isEmpty then some s!"{e.name}: saga obligations are registered but the entry is not a saga (saga := true)"
  else if e.saga && !missing.isEmpty then some s!"{e.name}: a saga must register the obligations {missing} (ADR-0067)"
  else if !unknown.isEmpty then some s!"{e.name}: unknown saga obligation ids {unknown}"
  else if ids.eraseDups.length != ids.length then some s!"{e.name}: a saga obligation id is registered twice"
  else none

def auditIn (env : Environment) (e : Entry) : IO (Array Obligation × Array Diagnostic) := do
  let mut obs : Array Obligation := #[]
  let mut diags : Array Diagnostic := #[]
  if let some m := sagaObligationProblem e then
    diags := diags.push { code := "E_SAGA_OBLIGATIONS", message := m }
  -- Spec fields, audited one by one (not the whole spec constant).
  if let some specConst := e.machine then
    match Verification.specFields env specConst with
    | .error m => diags := diags.push { code := "E_SPEC", message := m }
    | .ok (_, inv, initP, presP) =>
      if Verification.invIsTrivial env inv then
        let msg := s!"{specConst}: the model invariant is `True`; invariant obligations are vacuous and not reported"
        diags := diags.push { code := "I_TRIVIAL_INVARIANT", severity := "info", message := msg }
      else
        for (oid, pf) in [("model.initial_invariant", initP), ("model.preserves_invariant", presP)] do
          let stmt := s!"field of {specConst}"
          match Verification.auditExpr env pf with
          | .ok axs => obs := obs.push { id := oid, status := "proved", decl := specConst.toString, statement := stmt, axioms := axs.map (·.toString) }
          | .rejected axs bad =>
            let o : Obligation := { id := oid, status := "rejected", decl := specConst.toString, statement := stmt, axioms := axs.map (·.toString) }
            obs := obs.push o
            let msg := s!"{oid} depends on non-allowlisted axioms: {bad.toList}"
            diags := diags.push { code := "E_PROOF_AXIOM", obligationId := some oid, message := msg }
          | .missing => pure ()
  let checks := obligationChecks e
  let ids := checks.map (·.1)
  if ids.eraseDups.length != ids.length then
    diags := diags.push { code := "E_DUPLICATE_OBLIGATION", message := s!"duplicate obligation ids in {ids}" }
  for (oid, decl) in checks do
    let stmt ← Verification.ppType env decl
    match Verification.auditConst env decl with
    | .ok axs =>
      obs := obs.push { id := oid, status := "proved", decl := decl.toString, statement := stmt, axioms := axs.map (·.toString) }
      if oid.startsWith "safety." && !Verification.statementMentionsModule env decl e.module then
        let msg := s!"{decl}: its statement does not mention anything defined in {e.module}"
        diags := diags.push { code := "E_UNRELATED_STATEMENT", obligationId := some oid, message := msg }
    | .missing =>
      obs := obs.push { id := oid, status := "missing", decl := decl.toString, statement := stmt }
      diags := diags.push { code := "E_PROOF_MISSING", obligationId := some oid,
                            message := s!"declaration {decl} not found in compiled environment" }
    | .rejected axs bad =>
      obs := obs.push { id := oid, status := "rejected", decl := decl.toString, statement := stmt, axioms := axs.map (·.toString) }
      diags := diags.push { code := "E_PROOF_AXIOM", obligationId := some oid,
                            message := s!"{decl} depends on non-allowlisted axioms: {bad.toList}" }
  -- ADR-0062: upcast validity, one theorem per upcast, about that upcast
  unless e.upcasts.isEmpty do
    if e.upcastValidity.isEmpty then
      let msg := s!"the upcasts are proved compatible with the replay ({e.upcasts}), not to turn valid histories into valid ones: the new spec's theorems about valid histories (replay_safe) do not cover upcast old events. Register in upcast_validity one theorem per upcast, `D.Valid h → D'.Valid (h.map upcast)` (DomainC.DataDecider.upcast_valid; docs/guide.md)"
      diags := diags.push { code := "W_UPCAST_VALIDITY_MISSING", severity := "warning", message := msg }
    else if e.upcastValidity.length != e.upcasts.length then
      let msg := s!"{e.upcasts.length} upcast theorems need {e.upcasts.length} upcast validity theorems, got {e.upcastValidity.length}"
      diags := diags.push { code := "E_SCHEMA", message := msg }
    else
      for (th, i) in e.upcastValidity.zip (List.range e.upcastValidity.length) do
        let (some src, some dst, some ut) := (e.eventSchemas[i]?, e.eventSchemas[i + 1]?, e.upcasts[i]?) | continue
        let (some uc, some vc) := (env.find? ut, env.find? th) | continue
        let fns := ((listMapFns uc.type).filter (fun (a, b, _) => a == src && b == dst)).map (·.2.2)
        let mentionsValid := (vc.type.find? fun x => x.isConstOf ``DomainC.DataDecider.Valid).isSome
        let mapsUp := (listMapFns vc.type).any fun (a, b, f) => a == src && b == dst && fns.contains f
        unless mentionsValid && mapsUp do
          let msg := s!"{th}: the upcast validity theorem of version {i + 1} must state that a valid history (DomainC.DataDecider.Valid), mapped with the upcast of {ut} ({src} → {dst}), is valid"
          diags := diags.push { code := "E_UNRELATED_STATEMENT", obligationId := some s!"schema.upcastValid.{th}", message := msg }
  if obs.isEmpty then
    diags := diags.push { code := "E_NO_OBLIGATIONS", message := "entry declares no proof obligations; nothing can be verified" }
  -- Emitted code is computed by kernel reduction / lowering; compiled
  -- overrides in the spec are still rejected as a conservative measure.
  if let some specConst := e.machine then
    let ov := Verification.compiledOverrides env specConst
    unless ov.isEmpty do
      let msg := s!"spec depends on implemented_by/extern constants outside core: {ov.toList}"
      diags := diags.push { code := "E_COMPILED_OVERRIDE", message := msg }
  return (obs, diags)

def audit (e : Entry) : IO (Array Obligation × Array Diagnostic) := do
  auditIn (← Verification.loadEnv #[e.module, `DomainC.Model.Machine]) e

def lowerEntryDefs (e : Entry) : IO (Except (Array Diagnostic) (List IR.Def)) := do
  let env ← Verification.loadEnv #[e.module]
  let ctx : Core.Context := { fileName := "<domainc-worker>", fileMap := default }
  let (res, _, _) ← (Frontend.lowerDecls e.irDecls).toIO ctx { env }
  match res with
  | .ok defs => return .ok defs
  | .error d =>
    let dg : Diagnostic := { code := "E_UNSUPPORTED_SYNTAX", message := d.render, file := d.module.map toString, line := d.line, column := d.column }
    return .error #[dg]

/-- ADR-0062: the IR types of the event schemas, and the upcast function of
each upcast theorem (version i to i+1): the `f` of the `List.map f` with
`f : version i → version i+1` in the theorem's statement. -/
def eventSchemaInfo (e : Entry) : IO (Except String (List IR.Ty × List String)) := do
  if e.eventSchemas.isEmpty then return .ok ([], [])
  unless e.upcasts.length + 1 == e.eventSchemas.length do
    return .error s!"{e.eventSchemas.length} event schema versions need {e.eventSchemas.length - 1} upcast theorems, got {e.upcasts.length}"
  let env ← Verification.loadEnv #[e.module]
  let ctx : Core.Context := { fileName := "<domainc-worker>", fileMap := default }
  let mut tys : List IR.Ty := []
  for n in e.eventSchemas do
    let (ty, _, _) ← (Frontend.lowerTypeOf n).toIO ctx { env }
    match ty with
    | .error d => return .error d.render
    | .ok t => tys := tys ++ [t]
  let mut fns : List String := []
  for (th, i) in e.upcasts.zip (List.range e.upcasts.length) do
    let src := e.eventSchemas[i]!
    let dst := e.eventSchemas[i + 1]!
    let some ci := env.find? th | return .error s!"the upcast theorem {th} is not found"
    match ((listMapFns ci.type).filter (fun (a, b, _) => a == src && b == dst)).map (·.2.2) |>.eraseDups with
    | [f] => fns := fns ++ [f.toString]
    | [] => return .error s!"the statement of the upcast theorem {th} has no `List.map f` with a function `f : {src} → {dst}` (the upcast from version {i + 1} to {i + 2})"
    | fs => return .error s!"the statement of the upcast theorem {th} maps with several functions {src} → {dst}: {fs}"
  return .ok (tys, fns)

/-- Lowering with the Lean signatures (for translation validation). -/
def lowerEntryWithSigs (e : Entry) : IO (Except String (List IR.Def × List Frontend.LeanSig)) := do
  let env ← Verification.loadEnv #[e.module]
  let ctx : Core.Context := { fileName := "<domainc-worker>", fileMap := default }
  let (res, _, _) ← (Frontend.lowerDeclsWithSigs e.irDecls).toIO ctx { env }
  return res.mapError (·.render)

def lowerEntry (e : Entry) : IO (Except (Array Diagnostic) Json) := do
  return (← lowerEntryDefs e).map fun ds => IR.moduleToJson e.name (ds.map (·.erase))

/-- Elaborate the entry's source and attribute errors to obligations (D10). -/
def verifySource (e : Entry) (src : String) : IO (Array Obligation × Array Diagnostic × Bool) := do
  let dir ← Verification.compilerDir
  let _ ← Verification.loadEnv #[]   -- initialises the search path
  let path := (e.projectRoot.getD dir) / src
  unless ← path.pathExists do
    return (#[], #[{ code := "E_SOURCE", message := s!"source file {src} not found" }], false)
  let r ← Verification.elabFile path src e.module
  let mut ranges : Array (String × Nat × Nat) := #[]
  for (oid, decl) in obligationChecks e do
    if let some (a, b) ← Verification.declLines r.env decl then ranges := ranges.push (oid, a, b)
  let mut diags : Array Diagnostic := #[]
  let mut proofErr := false
  for m in r.messages do
    unless m.severity == .error do continue
    let text ← m.toString
    let ob := (ranges.find? fun (_, a, b) => a ≤ m.pos.line && m.pos.line ≤ b).map (·.1)
    if ob.isSome then proofErr := true
    let code := if ob.isSome then "E_PROOF_FAILED" else "E_ELAB"
    let dg : Diagnostic := { code, message := text.trimRight, obligationId := ob, file := some src, line := some m.pos.line, column := some m.pos.column }
    diags := diags.push dg
  let (obs, adiags) ← auditIn r.env e
  -- Audit failures are proof failures as well (Lean inserts sorry on error).
  return (obs, diags ++ adiags, proofErr || adiags.any (·.severity == "error"))

def rowJson (r : (String × String × Bool × String) × List String) : Json :=
  let ((src, cmd, ok, t), evs) := r
  let res : Json := if ok then Json.mkObj [("ok", t)] else Json.mkObj [("error", t)]
  Json.mkObj [("state", src), ("command", cmd), ("result", res),
    ("events", Json.arr (evs.toArray.map Json.str))]

/-- Module prefixes a project-side module may not use: they would shadow
the compiler's own modules or Lean's. -/
def reservedModulePrefixes : List String := ["DomainC", "Init", "Lean", "Std", "Lake", "Registry", "Main", "Tests"]

/-- A project-side entry from the request (#83, ADR-0033). The CLI sends it
only when the project opted in with `[trust] run_project_lean = true`; the
worker requires the flag again. The module must be compiled into the project
library and must not collide with a registered entry or a compiler module. -/
def projectEntry (entries : List Entry) (p : Json) (method : String) : IO (Except String Entry) := do
  unless (p.getObjValAs? Bool "trust").toOption == some true do
    return .error "project-side entries need `[trust] run_project_lean = true` in domainc.toml"
  let some d := (p.getObjVal? "entry").toOption | return .error "params.project.entry is required"
  let some lib := (p.getObjValAs? String "lib").toOption | return .error "params.project.lib is required"
  let some root := (p.getObjValAs? String "root").toOption | return .error "params.project.root is required"
  let dstr (k : String) : Option String := (d.getObjValAs? String k).toOption
  let dnames (k : String) : List Name := ((d.getObjValAs? (Array String) k).toOption.getD #[]).toList.map (·.toName)
  let some name := dstr "name" | return .error "project entry: name is required"
  let some modS := dstr "module" | return .error "project entry: module is required"
  let some src := dstr "source" | return .error "project entry: source is required"
  if entries.any (·.name == name) then
    return .error s!"project entry '{name}' has the same name as a registered entry"
  let module := modS.toName
  if reservedModulePrefixes.any (fun r => modS == r || modS.startsWith (r ++ ".")) ||
      entries.any (·.module == module) then
    return .error s!"project module '{modS}' collides with a compiler module"
  let olean := module.components.foldl (fun q c => q / c.toString) (System.FilePath.mk lib) |>.withExtension "olean"
  -- #134: `verify` elaborates the source itself; the CLI sends the entry
  -- even when compiling it failed (`compiled = false`), so the errors are
  -- attributed to obligations. Every other method needs the compiled module.
  let compiled := (p.getObjValAs? Bool "compiled").toOption.getD true
  unless method == "verify" && !compiled do
    unless ← olean.pathExists do
      return .error s!"project module '{modS}' is not compiled in {lib}"
  let compilerLib := (← Verification.compilerDir) / ".lake" / "build" / "lib" / "lean"
  let shadow := module.components.foldl (fun q c => q / c.toString) compilerLib |>.withExtension "olean"
  if ← shadow.pathExists then
    return .error s!"project module '{modS}' collides with a compiler module"
  let abs := match dnames "abstraction" with
    | [a, b, c] => some (a, b, c)
    | _ => none
  -- ADR-0048: flat arrays, like `abstraction`: triples (name, initial, apply) and pairs (read model, function)
  let strs (k : String) : List String := ((d.getObjValAs? (Array String) k).toOption.getD #[]).toList
  let rec triples : List String → Option (List (String × Name × Name))
    | [] => some []
    | a :: b :: c :: rest => (triples rest).map ((a, b.toName, c.toName) :: ·)
    | _ => none
  let rec pairs : List String → Option (List (String × Name))
    | [] => some []
    | a :: b :: rest => (pairs rest).map ((a, b.toName) :: ·)
    | _ => none
  let some projections := triples (strs "projections")
    | return .error "project entry: projections must be triples: read model name, initial, apply"
  let some queries := pairs (strs "queries")
    | return .error "project entry: queries must be pairs: read model name, function"
  -- ADR-0067 stage 3d: a `[[saga]]` table: its obligations as pairs (id, theorem)
  let some sagaObligations := pairs (strs "sagaObligations")
    | return .error "project entry: sagaObligations must be pairs: obligation id, theorem"
  let saga := (d.getObjValAs? Bool "saga").toOption.getD false
  Verification.projectLibPath.set [System.FilePath.mk lib]
  return .ok { projections, queries, saga, sagaObligations, name, module, safety := dnames "safety", fileStem := (name.splitOn ".").getLast!.decapitalize,
               source := some src, machine := (dstr "machine").map (·.toName),
               invariantCheck := (dstr "invariantCheck").map (·.toName), decider := (dstr "decider").map (·.toName),
               dataDecider := (d.getObjValAs? Bool "dataDecider").toOption.getD false,
               abstraction := abs, abstractDomain := (dstr "abstractDomain").map (·.toName),
               eventSchemas := dnames "eventSchemas", upcasts := dnames "upcasts", upcastValidity := dnames "upcastValidity", irDecls := dnames "irDecls",
               legacyEventSchema := (d.getObjValAs? Nat "legacyEventSchema").toOption,
               projectRoot := some (System.FilePath.mk root) }

/-- #211 / #217 (ADR-0043): translation validation with the cache. A hit
still elaborates the statements now, has the kernel check the cached proof
terms and runs the audit (`ProofCache.recheck`); only the tactic search is
skipped. Any failure validates afresh. Returns (validated?, messages,
timings, cache report). -/
def validateWithCache (module : Name) (defs : List IR.Def) (sigs : List Frontend.LeanSig) (cacheWanted : Bool)
    (cachedSource : Option String) (cachedProofs saveProofsTo : Option System.FilePath) :
    IO (Bool × List String × List (String × Nat) × Json) := do
  let src := Verified.validationSource module defs sigs
  let imports := #[module, `DomainC.Verified.ToIR, `DomainC.Verified.Compile]
  let mut reason : Option String := none
  if cacheWanted && cachedSource == some src then
    if let some p := cachedProofs then
      let tR ← IO.monoMsNow
      match ← Verified.ProofCache.recheck src imports defs.length p with
      | .ok parts =>
        let ms := (← IO.monoMsNow) - tR
        return (true, [], ("translation validation: cached proofs re-checked (statements, kernel, audit)", ms) ::
            parts.map (fun (n, t) => (s!"translation validation: re-check: {n}", t)),
          Json.mkObj [("status", Json.str "hit")])
      | .error m => reason := some m
  let save : Environment → IO Unit := fun env => match saveProofsTo with
    | some p => if cacheWanted then Verified.ProofCache.save env p else pure ()
    | none => pure ()
  let (ok0, msgs, tv) ← Verified.validateLoweringTimed module defs sigs save
  let why : List (String × Json) := match reason with | some m => [("reason", Json.str m)] | none => []
  let base : List (String × Json) := [("status", Json.str "miss")]
  let rep := if ok0 && saveProofsTo.isSome then Json.mkObj (base ++ [("source", Json.str src)] ++ why)
    else Json.mkObj (base ++ why)
  return (ok0, msgs, tv.map fun (n, ms) => (s!"translation validation: {n}", ms), rep)

def handle (entries : List Entry) (req : Request) : IO Response := do
  let tStart ← IO.monoMsNow
  let wantTimings := (req.params.getObjValAs? Bool "timings").toOption.getD false
  if req.method == "version" then
    return { id := req.id, status := .ok, result := Json.mkObj [
      ("protocol", (Protocol.version : Json)), ("compiler", compilerVersion),
      ("lean", Lean.versionString)] }
  let some entryName := (req.params.getObjValAs? String "entry").toOption
    | return errResp req.id .inputError "E_BAD_PARAMS" "params.entry (string) is required"
  let e ← match (req.params.getObjVal? "project").toOption with
    | some p =>
      match ← projectEntry entries p req.method with
      | .error m => return errResp req.id .inputError "E_PROJECT_ENTRY" m
      | .ok pe =>
        unless pe.name == entryName do
          return errResp req.id .inputError "E_PROJECT_ENTRY" s!"params.entry '{entryName}' differs from the project entry '{pe.name}'"
        pure pe
    | none =>
      match entries.find? (·.name == entryName) with
      | some e => pure e
      | none => return errResp req.id .inputError "E_UNKNOWN_ENTRY" s!"entry '{entryName}' is not registered"
  if req.method == "verify" then
    let some src := e.source
      | return errResp req.id .inputError "E_NO_SOURCE" s!"entry '{e.name}' has no registered source file"
    let (obs, ds, proofFailed) ← verifySource e src
    let ok := (ds.filter (·.severity == "error")).isEmpty
    let st : Status := if ok then .ok else if proofFailed then .proofFailed else .inputError
    return { id := req.id, status := st, diagnostics := ds, obligations := obs,
             verification := { model := if ok then "verified" else "not_verified" } }
  let (obs, diags1) ← audit e
  let mut diags0 := diags1
  if let some src := e.source then
    -- project-side modules are compiled from source by the CLI on every call
    if e.projectRoot.isNone && (← Verification.isStale src e.module) then
      diags0 := diags0.push { code := "E_STALE_BUILD", message := s!"{src} is newer than the compiled {e.module}; run `lake build` (generation audits the build)" }
  -- Machine data comes from reducing the audited environment, not from the
  -- worker binary, so audit and generation see the same definitions (#46).
  let mut diags := diags0
  let mut mdata : Option MachineData := none
  if let some c := e.machine then
    let env ← Verification.loadEnv #[e.module, `DomainC.Model.MachineData]
    match ← Verification.extractMachineData env c with
    | .error m => return { errResp req.id .unsupported "E_EXTRACT" s!"cannot extract machine data from {c}: {m}" with obligations := obs }
    | .ok d =>
      match Backend.TypeScript.validate d with
      | .error msg => return errResp req.id .unsupported "E_IDENT" msg
      | .ok () => mdata := some d
  let errors := diags.filter (·.severity == "error")
  let verified := errors.isEmpty
  let ver : Verification := { model := if verified then "verified" else "not_verified" }
  let proofCodes := ["E_PROOF_AXIOM", "E_PROOF_MISSING", "E_UNRELATED_STATEMENT", "E_NO_OBLIGATIONS",
                      "E_COMPILED_OVERRIDE", "E_DUPLICATE_OBLIGATION", "E_SPEC"]
  let status : Status := if verified then .ok
    else if errors.any (fun d => proofCodes.contains d.code) then .proofFailed else .inputError
  let base : Response := { id := req.id, status,
                           diagnostics := diags, verification := ver, obligations := obs }
  -- #184: durations of the phases (only reported when params.timings)
  let mut tms : Array (String × Nat) := #[("model gate (load, audit)", (← IO.monoMsNow) - tStart)]
  match req.method with
  | "check" | "lower" =>
    if e.irDecls.isEmpty then
      if req.method == "lower" then
        return errResp req.id .inputError "E_NO_IR" s!"entry '{e.name}' has no IR declarations"
      return base
    match ← lowerEntry e with
    | .error ds =>
      let st := if verified then Status.unsupported else Status.proofFailed
      return { base with status := st, diagnostics := diags ++ ds }
    | .ok ir => return { base with result := if req.method == "lower" then ir else Json.null }
  | "table" =>
    let some d := mdata
      | return errResp req.id .inputError "E_NO_MACHINE" (noMachineMsg e "table")
    let evs ← if d.rowEvents.length == d.rows.length then pure d.rowEvents
      else if d.rowEvents.isEmpty then pure (d.rows.map fun _ => [])
      else return errResp req.id .internalError "E_TABLE" "event table length does not match the transition table"
    return { base with result := Json.arr ((d.rows.zip evs).map rowJson).toArray }
  | "testgen" =>
    let some outDir := (req.params.getObjValAs? String "outDir").toOption
      | return errResp req.id .inputError "E_BAD_PARAMS" "params.outDir (string) is required"
    unless verified do return base  -- same verification gate as generation
    let dir : System.FilePath := outDir
    let mut files : Array (String × String) := #[]
    let mut warnDiags : Array Diagnostic := #[]
    if let some d := mdata then
      match TestGen.machineFixtures d with
      | .ok j => files := files.push (e.fileStem ++ ".fixtures.json", j.pretty ++ "\n")
      | .error m => return errResp req.id .internalError "E_TESTGEN" m
    unless e.irDecls.isEmpty do
      match ← lowerEntryDefs e with
      | .error ds => return { base with status := .unsupported, diagnostics := diags ++ ds }
      | .ok defs =>
        let name := if mdata.isSome then e.fileStem ++ ".logic.fixtures.json" else e.fileStem ++ ".fixtures.json"
        match TestGen.irFixtures defs with
        | .ok (j, missing) =>
          files := files.push (name, j.pretty ++ "\n")
          -- #174: the exploration is bounded; say which commands it never got accepted
          unless missing.isEmpty do
            let dg : Diagnostic := { code := "W_TESTGEN_COVERAGE", severity := "warning", message := s!"no accepted decide case was found for {missing} (bounded exploration: depth 6, 2 states per command per level, 256 states); add such cases to your own tests" }
            warnDiags := warnDiags.push dg
        | .error m => return errResp req.id .internalError "E_TESTGEN" m
        -- ADR-0050: traces of the runtime model, to compare the layers of `--arch clean` with
        if (req.params.getObjValAs? Bool "runtime").toOption.getD false then
          -- ADR-0067 stage 3d: traces of the model of driving a saga
          if e.saga then
            match (do let m ← Backend.SagaArch.analyze e.name e.fileStem defs; SagaGen.fixtures m defs : Except String Json) with
            | .ok j => files := files.push (e.fileStem ++ ".saga.fixtures.json", j.pretty ++ "\n")
            | .error m => return errResp req.id .unsupported "E_ARCH" m
          else
            if mdata.isSome then
              return errResp req.id .unsupported "E_ARCH" (Backend.CleanArch.need "the entry is a finite state machine")
            let fx : Except String Json := do
              let m ← Backend.CleanArch.analyze e.name e.fileStem defs
                (e.projections.map fun (n, a, b) => (n, a.toString, b.toString)) (e.queries.map fun (n, f) => (n, f.toString))
              RuntimeGen.fixtures m defs
            match fx with
            | .ok j => files := files.push (e.fileStem ++ ".runtime.fixtures.json", j.pretty ++ "\n")
            | .error m => return errResp req.id .unsupported "E_ARCH" m
    if (req.params.getObjValAs? Bool "runtime").toOption.getD false && e.irDecls.isEmpty then
      return errResp req.id .unsupported "E_ARCH" (Backend.CleanArch.need "the entry has no pure IR definitions")
    if files.isEmpty then
      return errResp req.id .inputError "E_NOTHING" s!"entry '{e.name}' has nothing to generate fixtures for"
    for (n, c) in files do IO.FS.writeFile (dir / n) c
    return { base with artifacts := files.map (·.1), diagnostics := base.diagnostics ++ warnDiags }
  | "graph" =>
    let abstract := (req.params.getObjValAs? Bool "abstract").toOption.getD false
    if !abstract then
      let some d := mdata
        | return errResp req.id .inputError "E_NO_MACHINE" (noMachineMsg e "graph")
      let v ← match Verification.certifyMachine e.name d obs errors with
        | .ok v => pure v
        | .error m =>
          let dg : Diagnostic := { code := "E_GATE", message := m }
          return { base with status := .proofFailed, diagnostics := diags.push dg }
      match Graph.Mermaid.emit v with
      | .ok mmd => return { base with result := Json.mkObj [("kind", "exact"), ("mermaid", mmd)] }
      | .error m => return errResp req.id .unsupported "E_EMIT" m
    let some (absN, decN, evoN) := e.abstraction
      | return errResp req.id .inputError "E_NO_ABSTRACTION" (s!"entry '{e.name}' registers no abstraction. " ++
          "Register `abstraction := some (``absState, ``decide, ``evolve)` in compiler/Registry.lean (see Domain.Bank)")
    let env ← Verification.loadEnv #[e.module]
    let ctx : Core.Context := { fileName := "<domainc-worker>", fileMap := default }
    let (res, _, _) ← (Frontend.lowerDecls ([absN, decN, evoN] ++ e.abstractDomain.toList)).toIO ctx { env }
    match res with
    | .error d => return errResp req.id .unsupported "E_UNSUPPORTED_SYNTAX" d.render
    | .ok defs =>
      let find (n : Name) := defs.find? (·.id == n.toString)
      let (some a, some dd, some ev) := (find absN, find decN, find evoN)
        | return errResp req.id .internalError "E_INTERNAL" "abstraction definitions missing after lowering"
      -- review B2/B3: same verification gate as generation; enum-valued abstraction only
      if let .error m := Verification.certifyIR e.name defs obs errors then
        let dg : Diagnostic := { code := "E_GATE", message := m }
        return { base with status := .proofFailed, diagnostics := diags.push dg }
      unless (match a.result with | .enum _ _ => true | _ => false) do
        return errResp req.id .inputError "E_ABSTRACT" "the abstraction must return a finite enumeration"
      let dom := e.abstractDomain.bind find
      -- #135: exploration bounds from the CLI (validated there; clamped here)
      let depth := min 8 ((req.params.getObjValAs? Nat "depth").toOption.getD 2)
      let maxStates := max 1 (min 4096 ((req.params.getObjValAs? Nat "maxStates").toOption.getD 256))
      match Explore.abstractGraph dd ev a dom (depth := depth) (maxStates := maxStates) with
      | .error m => return errResp req.id .internalError "E_ABSTRACT" m
      | .ok (edges, nodes) =>
        let mmd := Explore.abstractMermaid edges nodes
        let domMsg := match e.abstractDomain with
          | some d => s!" (samples restricted to {d} = true)"
          | none => " (all samples, including states that may be unreachable)"
        let msg := "abstract graph of OBSERVED transitions on sampled states" ++ domMsg ++ ": every edge has a concrete witness evaluated by the IR evaluator on the lowered definitions; sampled start states need not be reachable; missing edges or unreached abstract states prove nothing (no reachability guarantee)"
        let note : Diagnostic := { code := "I_ABSTRACT_UNDERAPPROX", severity := "info", message := msg }
        let ws := Json.arr (edges.toArray.map fun x => Json.mkObj [("src", x.src), ("label", x.label), ("dst", x.dst), ("witness", x.witness)])
        let res := Json.mkObj [("kind", "abstract-observed"), ("mermaid", mmd), ("edges", ws)]
        return { base with diagnostics := diags.push note, result := res }
  | "explore" =>
    let some d := mdata
      | return errResp req.id .inputError "E_NO_MACHINE" (noMachineMsg e "explore")
    let maxStates := (req.params.getObjValAs? Nat "maxStates").toOption.getD 10000
    let bad ← match e.invariantCheck, e.machine with
      | some chk, some c => do
        let env ← Verification.loadEnv #[e.module, `DomainC.Model.MachineData]
        match ← Verification.extractBadStates env c chk with
        | .ok b => pure b
        | .error m => return errResp req.id .unsupported "E_EXTRACT" m
      | _, _ => pure []
    let r := Explore.bfs d bad maxStates
    let stepJ := fun (st : Explore.Step) => Json.mkObj [("state", st.state), ("command", st.command), ("next", st.next)]
    -- "unreachable" is only claimed after a complete search; otherwise the
    -- remaining states are merely "unvisited".
    let notVisited := d.states.filter (!r.visited.contains ·)
    let isComplete := match r.outcome with | .complete => true | _ => false
    let base' : Json := Json.mkObj [("visited", Json.arr (r.visited.toArray.map Json.str)),
      (if isComplete then "unreachable" else "unvisited", Json.arr (notVisited.toArray.map Json.str)),
      ("maxStates", maxStates), ("checker", (e.invariantCheck.map toString).getD "")]
    match r.outcome with
    | .complete =>
      return { base with result := base'.mergeObj (Json.mkObj [("outcome", "complete")]) }
    | .inconclusive =>
      let msg := s!"state bound {maxStates} reached before exhausting the reachable states; nothing is claimed about unexplored states"
      let dg : Diagnostic := { code := "W_INCONCLUSIVE", message := msg }
      let res := base'.mergeObj (Json.mkObj [("outcome", "inconclusive")])
      return { base with status := .inconclusive, result := res, diagnostics := diags.push dg }
    | .counterexample path =>
      let replayed := Explore.replayPath d path
      -- the reported path must replay on the table and end in a bad state
      unless (replayed.map bad.contains).getD false do
        return errResp req.id .internalError "E_INTERNAL" "counterexample did not replay to a violating state"
      let res := base'.mergeObj (Json.mkObj [("outcome", "counterexample"),
        ("counterexample", Json.arr (path.toArray.map stepJ)), ("replayedTo", (replayed.getD "" : String))])
      let chk := (e.invariantCheck.map toString).getD ""
      let at_ := replayed.getD "?"
      let msg := s!"invariant checker {chk} fails at {at_} after {path.length} step(s): {path.map (·.command)}"
      let dg : Diagnostic := { code := "E_COUNTEREXAMPLE", message := msg }
      return { base with status := .proofFailed, result := res, diagnostics := diags.push dg }
  | "eval" =>
    let some declName := (req.params.getObjValAs? String "decl").toOption
      | return errResp req.id .inputError "E_BAD_PARAMS" "params.decl (string) is required"
    let arg := (req.params.getObjVal? "arg").toOption.getD Json.null
    match ← lowerEntryDefs e with
    | .error ds => return { base with status := .unsupported, diagnostics := diags ++ ds }
    | .ok defs =>
      let some d := defs.find? (·.id == declName)
        | return errResp req.id .inputError "E_UNKNOWN_DECL" s!"'{declName}' is not an IR declaration of {e.name}"
      match d.evalJson arg with
      | .ok v => return { base with result := v }
      | .error m => return errResp req.id .inputError "E_BAD_VALUE" m
  | "generate" =>
    let target := (req.params.getObjValAs? String "target").toOption.getD ""
    unless target == "typescript" || target == "go" || target == "rust" || target == "python" do
      return errResp req.id .unsupported "E_TARGET" s!"target '{target}' is not supported (typescript | go | rust | python)"
    if target == "python" && mdata.isSome then
      return errResp req.id .unsupported "E_TARGET" "target 'python' supports pure IR logic only (entries without a finite state machine)"
    if (target == "go" || target == "rust") && !e.irDecls.isEmpty && e.machine.isSome then
      return errResp req.id .unsupported "E_TARGET" s!"target '{target}' supports either a finite machine or pure IR logic per entry, not both"
    -- ADR-0047: `arch = "clean"` lays the output out as domain / application / adapters
    let arch := (req.params.getObjValAs? String "arch").toOption.getD ""
    unless arch == "" || arch == "clean" do
      return errResp req.id .unsupported "E_ARCH" s!"unknown architecture '{arch}' (clean)"
    if arch == "clean" then
      unless target == "typescript" || target == "python" do
        return errResp req.id .unsupported "E_ARCH" s!"--arch clean is implemented for the targets typescript and python (got '{target}')"
      if mdata.isSome || e.irDecls.isEmpty then
        return errResp req.id .unsupported "E_ARCH" (Backend.CleanArch.need "the entry has no pure IR definitions, or is a finite state machine")
    let strict := (req.params.getObjValAs? Bool "strict").toOption.getD true
    unless strict do
      return errResp req.id .unsupported "E_MODE" "only strict verification mode is implemented"
    let some outDir := (req.params.getObjValAs? String "outDir").toOption
      | return errResp req.id .inputError "E_BAD_PARAMS" "params.outDir (string) is required"
    unless verified do return base  -- verification gate: emit nothing
    let showErrors := (req.params.getObjValAs? Bool "graphErrors").toOption.getD false
    let backend := (req.params.getObjValAs? String "backend").toOption.getD "default"
    unless backend == "default" || backend == "verified" do
      return errResp req.id .unsupported "E_BACKEND" s!"unknown backend '{backend}' (default | verified)"
    -- A1: the proofs (compile_correct, translation validation) cover only the
    -- TypeScript printed from the proved `compile`; never claim them for other targets.
    if backend == "verified" && target != "typescript" then
      return errResp req.id .unsupported "E_BACKEND" s!"the verified backend exists only for target 'typescript' (got '{target}')"
    if backend == "verified" && (mdata.isSome || e.irDecls.isEmpty) then
      return errResp req.id .unsupported "E_BACKEND" "the verified backend covers pure IR logic only (entries without a state machine)"
    -- the verified backend's claim rests on this theorem: audit it too
    let mut obsV := obs
    let tCC ← IO.monoMsNow
    if backend == "verified" then
      let envV ← Verification.loadEnv #[`DomainC.Verified.Compile]
      let decl := ``DomainC.Verified.compile_correct
      match Verification.auditConst envV decl with
      | .ok axs =>
        let o : Obligation := { id := "backend.compile_correct", status := "proved", decl := decl.toString, statement := ← Verification.ppType envV decl, axioms := axs.map (·.toString) }
        obsV := obsV.push o
      | _ => return errResp req.id .internalError "E_BACKEND_PROOF" "DomainC.Verified.compile_correct failed the axiom audit"
    if backend == "verified" then tms := tms.push ("compile_correct (load, audit)", (← IO.monoMsNow) - tCC)
    -- ADR-0049: the layout follows the procedure modelled in DomainC.Runtime; audit its theorems
    if arch == "clean" && !e.saga then
      let envR ← Verification.loadEnv #[`DomainC.Model.Runtime]
      for (oid, decl) in runtimeObligations ++ (if e.projections.isEmpty then [] else runtimeReadModelObligations) do
        match Verification.auditConst envR decl with
        | .ok axs =>
          let o : Obligation := { id := oid, status := "proved", decl := decl.toString, statement := ← Verification.ppType envR decl, axioms := axs.map (·.toString) }
          obsV := obsV.push o
        | _ => return errResp req.id .internalError "E_RUNTIME_PROOF" s!"{decl} failed the axiom audit"
    let tEmit ← IO.monoMsNow
    let dir : System.FilePath := outDir
    let mut files : Array (String × String) := #[]
    if let some d := mdata then
      let v ← match Verification.certifyMachine e.name d obs errors with
        | .ok v => pure v
        | .error m => return { base with status := .proofFailed, diagnostics := diags.push { code := "E_GATE", message := m } }
      let code : Except String (String × String) :=
        if target == "go" then (do return (e.fileStem ++ ".go", ← Backend.Native.emitGo v (← Backend.Native.pkgName e.fileStem)))
        else if target == "rust" then (do let _ ← Backend.Native.pkgName e.fileStem; return (e.fileStem ++ ".rs", ← Backend.Native.emitRust v))
        else (do return (e.fileStem ++ ".ts", ← Backend.TypeScript.emit v))
      match code, Graph.Mermaid.emit v showErrors with
      | .ok (cn, cs), .ok mmd => files := files ++ #[(cn, cs), (e.fileStem ++ ".mmd", mmd)]
      | .error m, _ | _, .error m => return errResp req.id .unsupported "E_EMIT" m
    unless e.irDecls.isEmpty do
      match ← lowerEntryDefs e with
      | .error ds => return { base with status := .unsupported, diagnostics := diags ++ ds }
      | .ok defs =>
        let v ← match Verification.certifyIR e.name defs obs errors with
          | .ok v => pure v
          | .error m => return { base with status := .proofFailed, diagnostics := diags.push { code := "E_GATE", message := m } }
        if arch == "clean" then
          let (schemaTys, upcastFns) ← match ← eventSchemaInfo e with
            | .ok r => pure r
            | .error m => return errResp req.id .inputError "E_SCHEMA" m
          let laid : Except String (List Backend.CleanArch.File) := if e.saga then do
            -- ADR-0067 stage 3b: the layers that drive a saga
            let m ← Backend.SagaArch.analyze e.name e.fileStem v.defs
            let _ ← Backend.Native.pkgName e.fileStem
            if target == "python" then
              let (src, f) ← Backend.PythonIR.emitModuleWithFacade v
              Backend.SagaArch.Py.files m f src
            else
              let (src, info) ← if backend == "verified" then Verified.emitModuleWithInfo v else Backend.IRTS.emitModuleWithInfo v
              Backend.SagaArch.TS.files m info src
          else do
            for n in e.projections.flatMap (fun (_, a, b) => [a, b]) ++ e.queries.map (·.2) do
              unless e.irDecls.contains n do
                throw s!"--arch clean: {n} is registered as a projection or query but is not among the IR definitions (ir_decls)"
            let m ← Backend.CleanArch.analyze e.name e.fileStem v.defs
              (e.projections.map fun (n, a, b) => (n, a.toString, b.toString)) (e.queries.map fun (n, f) => (n, f.toString))
              schemaTys upcastFns (e.eventSchemas.map toString) e.legacyEventSchema
            let _ ← Backend.Native.pkgName e.fileStem
            if target == "python" then
              let (src, f) ← Backend.PythonIR.emitModuleWithFacade v
              Backend.CleanArch.Py.files m f src
            else
              let (src, info) ← if backend == "verified" then Verified.emitModuleWithInfo v else Backend.IRTS.emitModuleWithInfo v
              Backend.CleanArch.TS.files m info src
          match laid with
          | .ok fs => files := files ++ (fs.map fun x => (x.path, x.content)).toArray
          | .error m => return errResp req.id .unsupported "E_ARCH" m
        else
        let emitted := if target == "go" then (do Backend.GoIR.emitModule v (← Backend.Native.pkgName e.fileStem))
          else if target == "rust" then (do let _ ← Backend.Native.pkgName e.fileStem; Backend.RustIR.emitModule v)
          else if target == "python" then (do let _ ← Backend.Native.pkgName e.fileStem; Backend.PythonIR.emitModule v)
          else if backend == "verified" then Verified.emitModule v else Backend.IRTS.emitModule v
        match emitted with
        | .ok ts =>
          let name := if target == "go" then e.fileStem ++ ".go" else if target == "rust" then e.fileStem ++ ".rs"
            else if target == "python" then e.fileStem ++ ".py"
            else if e.machine.isSome then e.fileStem ++ ".logic.ts" else e.fileStem ++ ".ts"
          files := files.push (name, ts)
        | .error m => return errResp req.id .unsupported "E_EMIT" m
    -- Write only after every artifact was produced successfully.
    -- E07: event schema identity for the CLI's incompatible-change check
    let mut result : Json := Json.null
    unless e.eventSchemas.isEmpty do
      unless e.upcasts.length + 1 == e.eventSchemas.length do
        return errResp req.id .inputError "E_SCHEMA" s!"{e.eventSchemas.length} event schema versions need {e.eventSchemas.length - 1} upcast theorems, got {e.upcasts.length}"
      let env ← Verification.loadEnv #[e.module]
      let ctx : Core.Context := { fileName := "<domainc-worker>", fileMap := default }
      -- every version is reported (not only the latest) so the CLI can
      -- detect in-place edits of older versions (review A3)
      let mut vs : Array Json := #[]
      for (n, i) in e.eventSchemas.zip (List.range e.eventSchemas.length) do
        let (ty, _, _) ← (Frontend.lowerTypeOf n).toIO ctx { env }
        match ty with
        | .error d => return errResp req.id .unsupported "E_SCHEMA" d.render
        | .ok t => vs := vs.push (Json.mkObj [("version", (i + 1 : Nat)), ("type", n.toString), ("ir", t.toJson)])
      result := Json.mkObj [("eventSchemas", Json.arr vs)]
    for (n, c) in files do
      -- ADR-0047: artifacts of a layout live in subdirectories of the staging dir
      if let some parent := (dir / n).parent then IO.FS.createDirAll parent
      IO.FS.writeFile (dir / n) c
    -- backend=verified only when every artifact came from the proved compile
    -- (DomainC.Verified.compile_correct); emission stays not_verified.
    let mut ver := if backend == "verified" then { base.verification with backend := "verified" } else base.verification
    let mut diagsV := diags
    -- ADR-0062: without event schemas the layers keep no schema of the stored events
    if arch == "clean" && e.dataDecider && e.eventSchemas.isEmpty then
      let msg := "--arch clean: the entry declares no event_schemas, so the layers store events without their schema (version 2): a later change of the event type cannot be read through upcasts, the database records no fingerprint of the event schemas, and a layer whose event type changed is not refused when it opens the database (ADR-0062). Declare the decider's event type, e.g. event_schemas = [\"<Module>.Event\"], in domainc.toml (docs/guide.md), before the event type changes: the first layer declaring it to open a database then records its events stored without a schema as schema 1, which later schemas read through the upcasts (ADR-0065)"
      diagsV := diagsV.push { code := "W_EVENT_SCHEMAS_MISSING", severity := "warning", message := msg }
    let tvCacheParam := (req.params.getObjVal? "tvCache").toOption
    let cacheWanted := tvCacheParam.isSome && backend == "verified"
    let cachedSource := tvCacheParam.bind fun j => (j.getObjValAs? String "source").toOption
    let cachedProofs : Option System.FilePath := tvCacheParam.bind fun j => (j.getObjValAs? String "proofs").toOption
    let saveProofsTo : Option System.FilePath := tvCacheParam.bind fun j => (j.getObjValAs? String "saveProofs").toOption
    let mut tvCacheRep : Json := Json.null
    tms := tms.push ("lowering and emission", (← IO.monoMsNow) - tEmit)
    -- D17: translation validation of the lowering (kernel-checked per definition)
    if backend == "verified" then
      let tLow ← IO.monoMsNow
      match ← lowerEntryWithSigs e with
      | .error m =>
        let dg : Diagnostic := { code := "W_IR_NOT_VALIDATED", severity := "warning", message := m }
        diagsV := diagsV.push dg
      | .ok (defs, sigs) =>
        tms := tms.push ("lowering with signatures (validation)", (← IO.monoMsNow) - tLow)
        -- #211 (ADR-0043): the CLI may send the validation source of an earlier
        -- success under the same context key; elaboration is skipped only when
        -- the source generated now is exactly that text
        let (ok0, msgs, tv, rep) ← validateWithCache e.module defs sigs cacheWanted cachedSource cachedProofs saveProofsTo
        tms := tms ++ tv.toArray
        if cacheWanted then tvCacheRep := rep
        -- review B4: the validated IR must be exactly the IR that was emitted
        let emittedDefs ← lowerEntryDefs e
        let same := match emittedDefs with
          | .ok ed => ed.map (fun d => (d.id, d.erase.body)) == defs.map (fun d => (d.id, d.erase.body))
          | .error _ => false
        let ok := ok0 && same
        if !same then
          let dg : Diagnostic := { code := "W_IR_NOT_VALIDATED", severity := "warning", message := "validated IR differs from the emitted IR; ir stays not_verified" }
          diagsV := diagsV.push dg
        if ok then
          ver := { ver with ir := "verified" }
          let stmt := s!"for each of {defs.length} definitions: ∀ inputs, (lowered IR).eval (ToIR.conv inputs) = ToIR.conv (Lean definition inputs) [tv_i]; composed with compile_correct: evalJ (compile IR) = some (encode (ToIR.conv (Lean definition inputs))) [e2e_i]"
          let o : Obligation := { id := "ir.translation_validation", status := "proved", decl := "DomainC.IRValidation.tv_*", statement := stmt, axioms := #[] }
          obsV := obsV.push o
        else
          let msg := s!"translation validation of the lowering failed; ir stays not_verified: {msgs.take 4}"
          let dg : Diagnostic := { code := "W_IR_NOT_VALIDATED", severity := "warning", message := msg }
          diagsV := diagsV.push dg
    tms := tms.push ("total (worker)", (← IO.monoMsNow) - tStart)
    return { base with artifacts := files.map (·.1), verification := ver, obligations := obsV, diagnostics := diagsV, result,
                       timings := if wantTimings then tms else #[], tvCache := tvCacheRep }
  | m => return errResp req.id .inputError "E_UNKNOWN_METHOD" s!"unknown method '{m}'"

def main (entries : List Entry) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let resp ← match parseRequest input with
    | .error msg => pure (errResp "" .protocolError "E_BAD_REQUEST" msg)
    | .ok req =>
      try handle entries req
      catch ex => pure (errResp req.id .internalError "E_INTERNAL" (toString ex))
  IO.println resp.toJson.compress
  return 0

end DomainC.Worker
