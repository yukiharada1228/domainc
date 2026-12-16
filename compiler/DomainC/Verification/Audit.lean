import Lean
/-!
# Axiom audit (trust boundary, ADR-0005)

Collects the axioms a constant transitively depends on, using the *kernel*
environment. Only the standard axioms below are accepted in strict mode.
In particular `sorryAx` (from `sorry`/`admit`) and `Lean.ofReduceBool`
(from `native_decide`) are rejected.
-/
namespace DomainC.Verification
open Lean

def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

inductive AuditResult where
  | ok (axioms : Array Name)
  | missing
  | rejected (axioms : Array Name) (bad : Array Name)
  deriving Repr

def auditConst (env : Environment) (c : Name) : AuditResult :=
  if (env.checked.get.find? c).isNone then .missing
  else
    let (_, s) := ((CollectAxioms.collect c).run env).run {}
    let bad := s.axioms.filter (fun a => !allowedAxioms.contains a)
    if bad.isEmpty then .ok s.axioms else .rejected s.axioms bad

/-- Constants the definition of `c` transitively depends on. -/
def closure (env : Environment) (c : Name) : NameSet :=
  let (_, s) := ((CollectAxioms.collect c).run env).run {}
  s.visited

def isTrustedCoreModule (m : Name) : Bool :=
  [`Init, `Std, `Lean].any (·.isPrefixOf m)

/-- Constants in the closure of `c`, defined outside Lean's core libraries,
whose compiled code may differ from the kernel definition
(`@[implemented_by]`, `@[extern]`). Such code would make emitted artifacts
(computed by compiled code) diverge from what the proofs are about. -/
def compiledOverrides (env : Environment) (c : Name) : Array Name := Id.run do
  let mut bad := #[]
  for n in (closure env c).toList do
    let modName? := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
    let core := match modName? with
      | some m => isTrustedCoreModule m
      | none => false
    if !core && ((Compiler.getImplementedBy? env n).isSome || isExtern env n) then
      bad := bad.push n
  return bad.qsort Name.lt

/-- Kernel-checked type of `c`, pretty-printed. -/
def ppType (env : Environment) (c : Name) : IO String := do
  let some ci := env.find? c | return "<missing>"
  let ctx : Core.Context := { fileName := "<domainc-worker>", fileMap := default }
  let (fmt, _, _) ← (PrettyPrinter.ppExpr ci.type).toIO ctx { env }
  return fmt.pretty 1000000

def ppTypeOrMissing (env : Environment) (c : Name) : String :=
  match env.find? c with
  | some ci => toString ci.type.getAppFn.constName
  | none => "<missing>"

/-- Locate the Lean sysroot of the toolchain pinned by the compiler project.
The worker lives at `<compiler>/.lake/build/bin/<exe>`; `lean` is resolved
with that directory as cwd so elan honours `<compiler>/lean-toolchain`,
independent of the caller's working directory. `LEAN_SYSROOT` overrides. -/
def leanSysroot (compilerDir : System.FilePath) : IO System.FilePath := do
  if let some p ← IO.getEnv "LEAN_SYSROOT" then return p
  let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"], cwd := compilerDir }
  if out.exitCode != 0 then
    throw <| IO.userError s!"cannot locate Lean sysroot (lean --print-prefix in {compilerDir}): {out.stderr}"
  return out.stdout.trimRight

/-- Load the compiled `.olean`s of `modules` into a fresh environment. -/
def loadEnv (modules : Array Name) : IO Environment := do
  let app ← IO.appPath
  let buildDir := (app.parent.bind (·.parent)).getD "."
  let compilerDir := ((buildDir.parent).bind (·.parent)).getD "."
  initSearchPath (← leanSysroot compilerDir) [buildDir / "lib" / "lean"]
  importModules (modules.map ({ module := · })) {}

end DomainC.Verification
