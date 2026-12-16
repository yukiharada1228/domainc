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

/-- Lake's content hash of a text file (`Lake.Hash.ofText`, Lean 4.24). -/
def lakeTextHash (text : String) : UInt64 := mixHash 1723 text.crlfToLf.hash

/-- Find the hash Lake recorded for input path `p` in a trace JSON tree. -/
partial def findInputHash (target : System.FilePath) : Json → IO (Option String)
  | .arr xs => do
    if xs.size == 2 then
      if let (.str path, .str h) := (xs[0]!, xs[1]!) then
        if ← (System.FilePath.mk path).pathExists then
          if (← IO.FS.realPath path) == (← IO.FS.realPath target) then return some h
    for x in xs do
      if let some h ← findInputHash target x then return some h
    return none
  | .obj kvs => do
    for (_, v) in kvs.toArray do
      if let some h ← findInputHash target v then return some h
    return none
  | _ => return none

/-- Does the module's compiled build correspond to the current source?
Compares the source hash recorded in Lake's `.trace` with the file content.
`check`/`generate` audit the build, so a stale build is refused
(`E_STALE_BUILD`). Only the module's own source file is compared. -/
def isStale (src : String) (module : Name) : IO Bool := do
  let dir ← compilerDir
  let base := module.components.foldl (fun p c => p / c.toString) (dir / ".lake" / "build" / "lib" / "lean")
  let trace := base.withExtension "trace"
  let srcPath := dir / src
  unless ← srcPath.pathExists do return false
  unless ← trace.pathExists do return true
  let some j := (Json.parse (← IO.FS.readFile trace)).toOption | return true
  let some recorded := (j.getObjVal? "inputs").toOption | return true
  let some h ← findInputHash srcPath recorded | return true
  return h != toString (lakeTextHash (← IO.FS.readFile srcPath))

end DomainC.Verification
