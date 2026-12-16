import Lean
import DomainC.Verification.Audit
/-!
# Source-level verification (D10, plan §7.1)

Elaborates an entry's source file with Lean's own frontend and attributes
error messages (e.g. "unsolved goals") to proof obligations by source range.
Lean inserts `sorry` for a failed proof, so the axiom audit run on the
resulting environment rejects it as well — failure is reported twice, never
hidden. Elaboration executes the file's macros/elaborators: untrusted
sources are out of scope (docs/security/trust-boundary.md).
-/
namespace DomainC.Verification
open Lean Elab

/-- `<compiler>` directory derived from the worker's location. -/
def compilerDir : IO System.FilePath := do
  let app ← IO.appPath
  let buildDir := (app.parent.bind (·.parent)).getD "."
  return ((buildDir.parent).bind (·.parent)).getD "."

structure ElabResult where
  env : Environment
  messages : List Message

/-- Elaborate `path` as module `mainModule` (search path must be initialised). -/
def elabFile (path : System.FilePath) (displayName : String) (mainModule : Name) : IO ElabResult := do
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input displayName
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let env := env.setMainModule mainModule
  let cmdState := Command.mkState env messages {}
  let s ← IO.processCommands inputCtx parserState cmdState
  return { env := s.commandState.env, messages := s.commandState.messages.toList }

/-- Range (start line, end line) of a declaration in `env`. -/
def declLines (env : Environment) (n : Name) : IO (Option (Nat × Nat)) := do
  let ctx : Core.Context := { fileName := "<domainc-worker>", fileMap := default }
  let (r, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx { env }
  return r.map fun rs => (rs.range.pos.line, rs.range.endPos.line)

end DomainC.Verification
