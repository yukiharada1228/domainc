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

/-- Audit an arbitrary expression (e.g. one field of a structure value). -/
def auditExpr (env : Environment) (e : Expr) : AuditResult := Id.run do
  let mut st : CollectAxioms.State := {}
  for c in e.getUsedConstants do
    let ((), st') := ((CollectAxioms.collect c).run env).run st
    st := st'
  let bad := st.axioms.filter (fun a => !allowedAxioms.contains a)
  if bad.isEmpty then .ok st.axioms else .rejected st.axioms bad

/-- Fields of a `DomainC.Spec` constant, by kernel reduction:
(machine, Inv, initialInv proof, preserves proof). -/
def specFields (env : Environment) (c : Name) : Except String (Expr × Expr × Expr × Expr) := do
  let r ← match Kernel.whnf env {} (mkConst c) with
    | .ok r => pure r
    | .error _ => throw s!"cannot reduce {c}"
  match r.getAppFn.constName?, r.getAppArgs with
  | some `DomainC.Spec.mk, #[m, inv, i, p] => pure (m, inv, i, p)
  | _, _ => throw s!"{c} does not reduce to a Spec structure value"

/-- Is the invariant literally `fun _ => True`? Such an invariant makes the
two model obligations vacuous; they are then not reported as proved. -/
def invIsTrivial (env : Environment) (inv : Expr) : Bool :=
  match Kernel.whnf env {} inv with
  | .ok (.lam _ _ body _) => !body.hasLooseBVars && body.consumeMData.isConstOf ``True
  | _ => false

/-- Module that defines constant `n`. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?

/-- Does the type of `n` mention some constant defined in module `m`?
(Rejects statements unrelated to the entry, such as `True`.) -/
def statementMentionsModule (env : Environment) (n : Name) (m : Name) : Bool :=
  match env.find? n with
  | some ci => ci.type.getUsedConstants.any fun c =>
      moduleOf env c == some m ||
      -- constants of the module being elaborated (verify) have no module index
      ((env.getModuleIdxFor? c).isNone && env.mainModule == m && env.contains c)
  | none => false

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

/-- Extra `.olean` directories searched after the compiler's own build:
the project's `.domainc/build/lib/lean` when the request carries a trusted
project-side entry (#83, ADR-0033). Empty otherwise. -/
initialize projectLibPath : IO.Ref (List System.FilePath) ← IO.mkRef []

/-- Environments already imported by this process, by module list and
search path (#206). An `Environment` is an immutable value, so one import
serves every phase of a request; the worker handles one request per process. -/
initialize envCache : IO.Ref (List ((Array Name × List System.FilePath) × Environment)) ← IO.mkRef []

/-- The Lean sysroot, computed once per process (#206). -/
initialize sysrootCache : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- Load the compiled `.olean`s of `modules` into an environment. Within one
process, the same modules on the same search path are imported once (#206). -/
def loadEnv (modules : Array Name) : IO Environment := do
  let app ← IO.appPath
  let buildDir := (app.parent.bind (·.parent)).getD "."
  let compilerDir := ((buildDir.parent).bind (·.parent)).getD "."
  let sysroot ← match ← sysrootCache.get with
    | some r => pure r
    | none => do let r ← leanSysroot compilerDir; sysrootCache.set (some r); pure r
  let path := [buildDir / "lib" / "lean"] ++ (← projectLibPath.get)
  initSearchPath sysroot path
  let key := (modules, path)
  if let some (_, env) := (← envCache.get).find? (·.1 == key) then return env
  let env ← importModules (modules.map ({ module := · })) {}
  envCache.modify ((key, env) :: ·)
  return env

end DomainC.Verification
