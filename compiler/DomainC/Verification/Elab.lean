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

/-- Elaborate source text (not a file) as module `mainModule`. -/
def elabString (input : String) (displayName : String) (mainModule : Name) : IO ElabResult := do
  let inputCtx := Parser.mkInputContext input displayName
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let env := env.setMainModule mainModule
  let cmdState := Command.mkState env messages {}
  let s ← IO.processCommands inputCtx parserState cmdState
  return { env := s.commandState.env, messages := s.commandState.messages.toList }

/-- Elaborate a file given as chunks, in order, with one environment and
command state (#184): the first chunk holds the header. Equivalent to
elaborating the concatenation (the same commands in the same order); each
chunk is timed (milliseconds). Messages name the chunk in their file name. -/
def elabChunks (chunks : List (String × String)) (displayName : String) (mainModule : Name) :
    IO (ElabResult × List (String × Nat)) := do
  let some (n0, c0) := chunks.head? | throw (IO.userError "elabChunks: no chunks")
  let t0 ← IO.monoMsNow
  let inputCtx := Parser.mkInputContext c0 s!"{displayName}[{n0}]"
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let env := env.setMainModule mainModule
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages {})
  -- each call returns the messages of its own commands only: collect them
  -- per chunk (otherwise a later chunk drops an earlier chunk's errors)
  let mut msgs : List Message := s.commandState.messages.toList
  let mut cmdState := { s.commandState with messages := {} }
  let mut timings : List (String × Nat) := [(n0, (← IO.monoMsNow) - t0)]
  for (n, c) in chunks.drop 1 do
    let t ← IO.monoMsNow
    let ictx := Parser.mkInputContext c s!"{displayName}[{n}]"
    let s ← IO.processCommands ictx {} cmdState
    msgs := msgs ++ s.commandState.messages.toList
    cmdState := { s.commandState with messages := {} }
    timings := timings ++ [(n, (← IO.monoMsNow) - t)]
  return ({ env := cmdState.env, messages := msgs }, timings)

/-- Range (start line, end line) of a declaration in `env`. -/
def declLines (env : Environment) (n : Name) : IO (Option (Nat × Nat)) := do
  let ctx : Core.Context := { fileName := "<domainc-worker>", fileMap := default }
  let (r, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx { env }
  return r.map fun rs => (rs.range.pos.line, rs.range.endPos.line)

/-- Lake's content hash of a text file (`Lake.Hash.ofText`, Lean 4.24). -/
def lakeTextHash (text : String) : UInt64 := mixHash 1723 text.crlfToLf.hash

/-- Path components without `.`/`..` (used to match Lake's recorded
absolute paths by suffix, so an installed/relocated build still matches). -/
def cleanComponents (p : String) : List String :=
  (p.splitOn "/").filter fun c => c != "" && c != "." && c != ".."

/-- Find the hash Lake recorded for an input whose path ends with the
components of `rel` (relative to the compiler directory). -/
partial def findInputHash (rel : List String) : Json → Option String
  | .arr xs =>
    let direct : Option String :=
      if xs.size == 2 then
        match xs[0]!, xs[1]! with
        | .str path, .str h =>
          let comps := cleanComponents path
          if !rel.isEmpty && comps.length ≥ rel.length && comps.drop (comps.length - rel.length) == rel
          then some h else none
        | _, _ => none
      else none
    direct.orElse fun _ => xs.toList.firstM (findInputHash rel)
  | .obj kvs => kvs.toArray.toList.firstM fun (_, v) => findInputHash rel v
  | _ => none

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
  let some h := findInputHash (cleanComponents src) recorded | return true
  return h != toString (lakeTextHash (← IO.FS.readFile srcPath))

end DomainC.Verification
