import DomainC.Model.Spec
import DomainC.Verification.Audit
import DomainC.Verification.Elab
import DomainC.Verification.Extract
import DomainC.Verification.Gate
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
  /-- Pure-logic definitions to lower to IR (allow-list frontend, D08). -/
  irDecls : List Name := []

/-- Generic theorems every finite machine relies on, audited by name. -/
def genericObligations : List (String × Name) := [
  ("model.step_relation_sound_complete", ``DomainC.Machine.step_iff_transition),
  ("model.determinism", ``DomainC.Machine.transition_deterministic),
  ("model.table_sound", ``DomainC.Machine.table_sound),
  ("model.table_complete", ``DomainC.Machine.table_complete)]

def errResp (id : String) (st : Status) (code msg : String) (ob : Option String := none) : Response :=
  { id, status := st, diagnostics := #[{ code, message := msg, obligationId := ob }] }

/-- Run the strict-mode audit. Returns obligations and failure diagnostics. -/
def obligationChecks (e : Entry) : List (String × Name) :=
  let specConst := e.machine.getD Name.anonymous
  (if e.machine.isSome then
    [("model.initial_invariant", specConst), ("model.preserves_invariant", specConst)] else []) ++
  e.safety.map (fun n => ("safety." ++ n.toString, n)) ++
  (if e.machine.isSome then genericObligations else [])

def auditIn (env : Environment) (e : Entry) : IO (Array Obligation × Array Diagnostic) := do
  let mut obs := #[]
  let mut diags := #[]
  let specConst := e.machine.getD Name.anonymous
  let checks := obligationChecks e
  if checks.isEmpty then
    diags := diags.push { code := "E_NO_OBLIGATIONS", message := "entry declares no proof obligations; nothing can be verified" }
  let ids := checks.map (·.1)
  if ids.eraseDups.length != ids.length then
    diags := diags.push { code := "E_DUPLICATE_OBLIGATION", message := s!"duplicate obligation ids in {ids}" }
  for (oid, decl) in checks do
    let stmt ← if decl == specConst then
        pure s!"proof field of {decl} : {Verification.ppTypeOrMissing env decl}"
      else Verification.ppType env decl
    match Verification.auditConst env decl with
    | .ok axs =>
      obs := obs.push { id := oid, status := "proved", decl := decl.toString, statement := stmt,
                        axioms := axs.map (·.toString) }
    | .missing =>
      obs := obs.push { id := oid, status := "missing", decl := decl.toString, statement := stmt }
      diags := diags.push { code := "E_PROOF_MISSING", obligationId := some oid,
                            message := s!"declaration {decl} not found in compiled environment" }
    | .rejected axs bad =>
      obs := obs.push { id := oid, status := "rejected", decl := decl.toString, statement := stmt,
                        axioms := axs.map (·.toString) }
      diags := diags.push { code := "E_PROOF_AXIOM", obligationId := some oid,
                            message := s!"{decl} depends on non-allowlisted axioms: {bad.toList}" }
  -- Emitted code is computed by compiled code; forbid compiled overrides.
  -- (IR is lowered from kernel definitions, so this applies to the machine path.)
  let ov := if e.machine.isSome then Verification.compiledOverrides env specConst else #[]
  unless ov.isEmpty do
    let msg := s!"spec depends on implemented_by/extern constants outside core: {ov.toList}"
    diags := diags.push { code := "E_COMPILED_OVERRIDE", message := msg }
  return (obs, diags)
/-- Lower the entry's registered IR declarations. Returns the IR module JSON
or position-carrying diagnostics. -/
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

def lowerEntry (e : Entry) : IO (Except (Array Diagnostic) Json) := do
  return (← lowerEntryDefs e).map fun ds => IR.moduleToJson e.name (ds.map (·.erase))

/-- Elaborate the entry's source and attribute errors to obligations (D10). -/
def verifySource (e : Entry) (src : String) : IO (Array Obligation × Array Diagnostic × Bool) := do
  let dir ← Verification.compilerDir
  let _ ← Verification.loadEnv #[]   -- initialises the search path
  let path := dir / src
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
  return (obs, diags ++ adiags, proofErr || !adiags.isEmpty)

def rowJson (r : (String × String × Bool × String) × List String) : Json :=
  let ((src, cmd, ok, t), evs) := r
  let res : Json := if ok then Json.mkObj [("ok", t)] else Json.mkObj [("error", t)]
  Json.mkObj [("state", src), ("command", cmd), ("result", res),
    ("events", Json.arr (evs.toArray.map Json.str))]

def handle (entries : List Entry) (req : Request) : IO Response := do
  if req.method == "version" then
    return { id := req.id, status := .ok, result := Json.mkObj [
      ("protocol", (Protocol.version : Json)), ("compiler", compilerVersion),
      ("lean", Lean.versionString)] }
  let some entryName := (req.params.getObjValAs? String "entry").toOption
    | return errResp req.id .inputError "E_BAD_PARAMS" "params.entry (string) is required"
  let some e := entries.find? (·.name == entryName)
    | return errResp req.id .inputError "E_UNKNOWN_ENTRY" s!"entry '{entryName}' is not registered"
  if req.method == "verify" then
    let some src := e.source
      | return errResp req.id .inputError "E_NO_SOURCE" s!"entry '{e.name}' has no registered source file"
    let (obs, ds, proofFailed) ← verifySource e src
    let ok := ds.isEmpty
    let st : Status := if ok then .ok else if proofFailed then .proofFailed else .inputError
    return { id := req.id, status := st, diagnostics := ds, obligations := obs,
             verification := { model := if ok then "verified" else "not_verified" } }
  let (obs, diags0) ← audit e
  -- Machine data comes from reducing the audited environment, not from the
  -- worker binary, so audit and generation see the same definitions (#46).
  let mut diags := diags0
  let mut mdata : Option MachineData := none
  if let some c := e.machine then
    let env ← Verification.loadEnv #[e.module, `DomainC.Model.MachineData]
    match ← Verification.extractMachineData env c with
    | .error m => diags := diags.push { code := "E_EXTRACT", message := s!"cannot extract machine data from {c}: {m}" }
    | .ok d =>
      match Backend.TypeScript.validate d with
      | .error msg => return errResp req.id .unsupported "E_IDENT" msg
      | .ok () => mdata := some d
  let verified := diags.isEmpty
  let ver : Verification := { model := if verified then "verified" else "not_verified" }
  let base : Response := { id := req.id, status := if verified then .ok else .proofFailed,
                           diagnostics := diags, verification := ver, obligations := obs }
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
      | return errResp req.id .inputError "E_NO_MACHINE" s!"entry '{e.name}' has no (extractable) state machine"
    let evs := if d.rowEvents.length == d.rows.length then d.rowEvents else d.rows.map fun _ => []
    return { base with result := Json.arr ((d.rows.zip evs).map rowJson).toArray }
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
    unless target == "typescript" do
      return errResp req.id .unsupported "E_TARGET" s!"target '{target}' is not supported (only 'typescript')"
    let strict := (req.params.getObjValAs? Bool "strict").toOption.getD true
    unless strict do
      return errResp req.id .unsupported "E_MODE" "only strict verification mode is implemented"
    let some outDir := (req.params.getObjValAs? String "outDir").toOption
      | return errResp req.id .inputError "E_BAD_PARAMS" "params.outDir (string) is required"
    unless verified do return base  -- verification gate: emit nothing
    let showErrors := (req.params.getObjValAs? Bool "graphErrors").toOption.getD false
    let dir : System.FilePath := outDir
    let mut files : Array (String × String) := #[]
    if let some d := mdata then
      let some v := (Verification.certifyMachine e.name d obs diags).toOption
        | return { base with status := .proofFailed }
      match Backend.TypeScript.emit v, Graph.Mermaid.emit v showErrors with
      | .ok ts, .ok mmd => files := files ++ #[(e.fileStem ++ ".ts", ts), (e.fileStem ++ ".mmd", mmd)]
      | .error m, _ | _, .error m => return errResp req.id .unsupported "E_EMIT" m
    unless e.irDecls.isEmpty do
      match ← lowerEntryDefs e with
      | .error ds => return { base with status := .unsupported, diagnostics := diags ++ ds }
      | .ok defs =>
        let some v := (Verification.certifyIR e.name defs obs diags).toOption
          | return { base with status := .proofFailed }
        match Backend.IRTS.emitModule v with
        | .ok ts =>
          let name := if e.machine.isSome then e.fileStem ++ ".logic.ts" else e.fileStem ++ ".ts"
          files := files.push (name, ts)
        | .error m => return errResp req.id .unsupported "E_EMIT" m
    -- Write only after every artifact was produced successfully.
    for (n, c) in files do IO.FS.writeFile (dir / n) c
    return { base with artifacts := files.map (·.1) }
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
