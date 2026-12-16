import DomainC.Model.Spec
import DomainC.Verification.Audit
import DomainC.Backend.TypeScript
import DomainC.Graph.Mermaid
import DomainC.Protocol.V1
import DomainC.Frontend.Lower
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
  specConst : Name
  spec : DomainC.Spec
  /-- Required business-safety theorems (all must exist and pass the audit). -/
  safety : List Name
  fileStem : String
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
def audit (e : Entry) : IO (Array Obligation × Array Diagnostic) := do
  let env ← Verification.loadEnv #[e.module, `DomainC.Model.Machine]
  let mut obs := #[]
  let mut diags := #[]
  let checks : List (String × Name) :=
    [("model.initial_invariant", e.specConst), ("model.preserves_invariant", e.specConst)] ++
    e.safety.map (fun n => ("safety." ++ n.toString, n)) ++ genericObligations
  let ids := checks.map (·.1)
  if ids.eraseDups.length != ids.length then
    diags := diags.push { code := "E_DUPLICATE_OBLIGATION", message := s!"duplicate obligation ids in {ids}" }
  for (oid, decl) in checks do
    let stmt ← if decl == e.specConst then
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
  let ov := Verification.compiledOverrides env e.specConst
  unless ov.isEmpty do
    let msg := s!"spec depends on implemented_by/extern constants outside core: {ov.toList}"
    diags := diags.push { code := "E_COMPILED_OVERRIDE", message := msg }
  return (obs, diags)
/-- Lower the entry's registered IR declarations. Returns the IR module JSON
or position-carrying diagnostics. -/
def lowerEntry (e : Entry) : IO (Except (Array Diagnostic) Json) := do
  let env ← Verification.loadEnv #[e.module]
  let ctx : Core.Context := { fileName := "<domainc-worker>", fileMap := default }
  let (res, _, _) ← (e.irDecls.mapM Frontend.lowerDecl).toIO ctx { env }
  let mut defs := #[]
  let mut diags := #[]
  for r in res do
    match r with
    | .ok d => defs := defs.push d.erase
    | .error d =>
      let dg : Diagnostic := { code := "E_UNSUPPORTED_SYNTAX", message := d.render, file := d.module.map toString, line := d.line, column := d.column }
      diags := diags.push dg
  if diags.isEmpty then return .ok (IR.moduleToJson e.name defs.toList)
  else return .error diags

def rowJson (M : Machine) (r : M.Row) : Json :=
  let res : Json := match r.result with
    | .ok s => Json.mkObj [("ok", FiniteEnum.ident s)]
    | .error e => Json.mkObj [("error", FiniteEnum.ident e)]
  Json.mkObj [("state", FiniteEnum.ident r.src), ("command", FiniteEnum.ident r.cmd), ("result", res)]

def handle (entries : List Entry) (req : Request) : IO Response := do
  if req.method == "version" then
    return { id := req.id, status := .ok, result := Json.mkObj [
      ("protocol", (Protocol.version : Json)), ("compiler", compilerVersion),
      ("lean", Lean.versionString)] }
  let some entryName := (req.params.getObjValAs? String "entry").toOption
    | return errResp req.id .inputError "E_BAD_PARAMS" "params.entry (string) is required"
  let some e := entries.find? (·.name == entryName)
    | return errResp req.id .inputError "E_UNKNOWN_ENTRY" s!"entry '{entryName}' is not registered"
  let M := e.spec.machine
  match Backend.TypeScript.validate M with
  | .error msg => return errResp req.id .unsupported "E_IDENT" msg
  | .ok () => pure ()
  let (obs, diags) ← audit e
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
    return { base with result := Json.arr (M.table.map (rowJson M)).toArray }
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
    match Backend.TypeScript.emit M e.name, Graph.Mermaid.emit M showErrors with
    | .ok ts, .ok mmd =>
      let dir : System.FilePath := outDir
      let tsName := e.fileStem ++ ".ts"
      let mmdName := e.fileStem ++ ".mmd"
      IO.FS.writeFile (dir / tsName) ts
      IO.FS.writeFile (dir / mmdName) mmd
      return { base with artifacts := #[tsName, mmdName] }
    | .error m, _ | _, .error m => return errResp req.id .unsupported "E_EMIT" m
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
