import Lean.Data.Json
/-!
# Protocol v1 (worker side)

One request per process on stdin, exactly one JSON response line on stdout.
The JSON Schema in `protocol/v1.schema.json` is normative.
-/
namespace DomainC.Protocol
open Lean

def version : Nat := 1
def compilerVersion : String := "0.1.0"

structure Diagnostic where
  code : String
  severity : String := "error"
  message : String
  obligationId : Option String := none
  file : Option String := none
  line : Option Nat := none
  column : Option Nat := none

def Diagnostic.toJson (d : Diagnostic) : Json :=
  let base : List (String × Json) :=
    [("code", d.code), ("severity", d.severity), ("message", d.message)]
  let opt : List (String × Json) :=
    (d.obligationId.map (fun v => ("obligationId", Json.str v))).toList ++
    (d.file.map (fun v => ("file", Json.str v))).toList ++
    (d.line.map (fun v => ("line", (v : Json)))).toList ++
    (d.column.map (fun v => ("column", (v : Json)))).toList
  Json.mkObj (base ++ opt)

/-- Status values; the Go CLI maps them to exit codes. -/
inductive Status where
  | ok | inputError | proofFailed | unsupported | protocolError | inconclusive | internalError

def Status.toString : Status → String
  | .ok => "ok" | .inputError => "input_error" | .proofFailed => "proof_failed"
  | .unsupported => "unsupported" | .protocolError => "protocol_error" | .inconclusive => "inconclusive"
  | .internalError => "internal_error"

structure Verification where
  model : String := "not_verified"
  ir : String := "not_verified"
  backend : String := "not_verified"
  emission : String := "not_verified"

def Verification.toJson (v : Verification) : Json :=
  Json.mkObj [("model", v.model), ("ir", v.ir), ("backend", v.backend), ("emission", v.emission)]

structure Obligation where
  id : String
  status : String
  decl : String
  /-- Kernel-checked type of `decl`, pretty-printed (not free text). -/
  statement : String := ""
  axioms : Array String := #[]

def Obligation.toJson (o : Obligation) : Json :=
  Json.mkObj [("id", o.id), ("status", o.status), ("decl", o.decl), ("statement", o.statement),
    ("axioms", Json.arr (o.axioms.map Json.str))]

structure Response where
  id : String
  status : Status
  diagnostics : Array Diagnostic := #[]
  verification : Verification := {}
  obligations : Array Obligation := #[]
  artifacts : Array String := #[]
  result : Json := Json.null

def Response.toJson (r : Response) : Json :=
  Json.mkObj [
    ("version", (version : Json)), ("id", r.id), ("status", r.status.toString),
    ("diagnostics", Json.arr (r.diagnostics.map Diagnostic.toJson)),
    ("verification", r.verification.toJson),
    ("obligations", Json.arr (r.obligations.map Obligation.toJson)),
    ("artifacts", Json.arr (r.artifacts.map fun (p : String) => Json.mkObj [("path", Json.str p)])),
    ("result", r.result)]

structure Request where
  id : String
  method : String
  params : Json

def parseRequest (s : String) : Except String Request := do
  let j ← Json.parse s
  let v ← j.getObjValAs? Nat "version"
  unless v == version do throw s!"unsupported protocol version {v}"
  let id ← j.getObjValAs? String "id"
  let method ← j.getObjValAs? String "method"
  let params := (j.getObjVal? "params").toOption.getD (Json.mkObj [])
  return { id, method, params }

end DomainC.Protocol
