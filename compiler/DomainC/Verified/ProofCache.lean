import DomainC.Verified.Validate
/-!
# Reusing the proof terms of an earlier translation validation (#217, ADR-0043)

A successful translation validation elaborates the validation source: the
tactics search for proofs of `tv_i` / `e2e_i`. The search is the expensive
part. This module stores the declarations it produced and, for an identical
validation source, checks them again **without trusting the stored file**:

1. The statements are elaborated from the validation source now, with every
   theorem proved by tactics turned into an `axiom` of the same statement
   (`statementSource`). Nothing about what is claimed comes from the cache.
   These axioms exist only in this throw-away environment, which is used for
   the comparison and never for checking or auditing a proof.
2. Every declaration of that statement environment must be in the stored set:
   a theorem with exactly the same type, any other declaration (the IR terms
   `ir_i`, the `ToIR` instances, auxiliary matchers) with the same type and
   value. The stored set may only contain theorems and safe definitions.
3. The stored declarations are added with `addDecl` to the environment of the
   validation source's imports: the kernel type-checks every proof.
4. `tv_i` / `e2e_i` pass the axiom audit.

Any failure falls back to validating from scratch; it never yields success.
-/
namespace DomainC.Verified.ProofCache
open Lean

/-- The validation source with each theorem proved by tactics (`theorem … :=
by` followed by indented lines) turned into an `axiom` with the same
statement. Term proofs and definitions are kept. -/
def statementSource (src : String) : String := Id.run do
  let mut out : Array String := #[]
  let mut skipping := false
  for line in src.splitOn "\n" do
    if skipping then
      if line.startsWith " " || line.startsWith "\t" then continue
      skipping := false
    let pfx := if line.startsWith "theorem " then some "" else if line.startsWith "@[simp] theorem " then some "@[simp] " else none
    if let some attr := pfx then
      if line.endsWith ":= by" then
        let header := (line.drop (attr.length + "theorem ".length)).dropRight 5
        -- attributes are left out: they do not change the statement, and
        -- `@[simp]` on an axiom would add auxiliary lemmas of its own
        let _ := attr
        out := out.push ("axiom " ++ header.trimRight)
        skipping := true
        continue
    out := out.push line
  return "\n".intercalate out.toList

/-- Declarations added by an elaboration (not those of its imports). -/
def localConstants (env : Environment) : Array ConstantInfo :=
  env.toKernelEnv.constants.foldStage2 (fun cs _ c => cs.push c) #[]

/-- Store the declarations of a successful validation. -/
def save (env : Environment) (path : System.FilePath) : IO Unit := do
  let cs := localConstants env
  saveModuleData path `DomainC.IRValidationProofs
    { isModule := false, imports := #[], constNames := cs.map (·.name), constants := cs,
      extraConstNames := #[], entries := #[] }

private def usesSorryAx (e : Expr) : Bool := (e.find? (·.isConstOf ``sorryAx)).isSome

/-- A stored declaration as a kernel declaration; only theorems and safe
definitions are accepted. -/
private def toDecl : ConstantInfo → Except String Declaration
  | .thmInfo v => .ok (.thmDecl v)
  | .defnInfo v => if v.safety == .safe then .ok (.defnDecl v) else .error s!"{v.name} is not a safe definition"
  | c => .error s!"{c.name} is not a theorem or definition"

/-- Check the stored declarations against the statements elaborated now: a
statement (an axiom here) needs a stored theorem of the same type, a theorem
with a term proof a stored theorem of the same type, a definition a stored
definition with the same type and value. -/
private def matchStatements (stmts : Array ConstantInfo) (stored : Std.HashMap Name ConstantInfo) : Except String Unit := do
  for s in stmts do
    let some c := stored.get? s.name | throw s!"{s.name} is missing from the cached proofs"
    unless c.levelParams == s.levelParams && c.type == s.type do
      throw s!"the cached {s.name} states something else"
    match s, c with
    | .axiomInfo _, .thmInfo _ | .thmInfo _, .thmInfo _ => pure ()
    | .defnInfo sv, .defnInfo cv =>
      unless cv.value == sv.value && cv.safety == sv.safety do throw s!"the cached definition {s.name} differs"
    | .axiomInfo _, _ | .thmInfo _, _ | .defnInfo _, _ => throw s!"the cached {s.name} is of another kind"
    | _, _ => throw s!"{s.name}: unsupported declaration kind in the validation source"

/-- Add the stored declarations in dependency order; the kernel checks each. -/
private def addAll (env : Environment) (decls : Array (Name × Declaration × NameSet)) : Except String Environment := do
  let mut env := env
  let mut todo := decls
  while !todo.isEmpty do
    let (ready, rest) := todo.partition fun (_, _, deps) =>
      deps.toList.all fun d => (env.find? d).isSome || !(todo.any (·.1 == d))
    if ready.isEmpty then throw "the cached declarations depend on each other in a cycle"
    for (n, d, _) in ready do
      match env.addDeclCore (2000000 * 1000 : Nat).toUSize d none with
      | .ok e => env := e
      | .error _ => throw s!"the kernel rejected the cached {n}"
    todo := rest
  return env

/-- Load the stored declarations, add them to the environment of the imports
(the kernel checks each) and audit `tv_i` / `e2e_i`. Returns the stored
declarations for the comparison with the statements. -/
private def kernelCheck (imports : Array Name) (ndefs : Nat) (path : System.FilePath) :
    IO (Except String (Std.HashMap Name ConstantInfo × List (String × Nat))) := do
  let t0 ← IO.monoMsNow
  let (md, _region) ← readModuleData path
  let stored : Std.HashMap Name ConstantInfo := md.constants.foldl (fun m c => m.insert c.name c) {}
  let mut decls : Array (Name × Declaration × NameSet) := #[]
  for c in md.constants do
    match toDecl c with
    | .error e => return .error e
    | .ok d => decls := decls.push (c.name, d, c.getUsedConstantsAsSet)
  let base ← Verification.loadEnv imports
  let t1 ← IO.monoMsNow
  let env ← match addAll base decls with
    | .ok e => pure e
    | .error e => return .error e
  let t2 ← IO.monoMsNow
  for i in List.range ndefs do
    for pre in ["tv_", "e2e_"] do
      let n := Name.mkSimple s!"{pre}{i}"
      match Verification.auditConst env n with
      | .ok _ => pure ()
      | .missing => return .error s!"{pre}{i} is missing"
      | .rejected _ bad => return .error s!"{pre}{i} uses {bad.toList}"
  let t3 ← IO.monoMsNow
  return .ok (stored, [("load cached proofs and imports", t1 - t0), ("kernel check of the cached proofs", t2 - t1), ("audit", t3 - t2)])

/-- Elaborate the statements now; check the stored proofs with the kernel and
audit them; then require that the stored declarations state exactly the
statements. The statement elaboration and the kernel check do not depend on
each other and run at the same time; success needs both and the comparison.
`imports` are the validation source's imports. -/
def recheck (src : String) (imports : Array Name) (ndefs : Nat) (path : System.FilePath) :
    IO (Except String (List (String × Nat))) := do
  let kernelTask ← IO.asTask (kernelCheck imports ndefs path) .dedicated
  let t0 ← IO.monoMsNow
  -- 1. statements from the source, now
  let stmtSrc := statementSource src
  let (r, _) ← Verification.elabChunks [("statements", stmtSrc)] "<ir-validation-statements>" `DomainC.IRValidation
  let tS := (← IO.monoMsNow) - t0
  let kernel ← IO.wait kernelTask
  for m in r.messages do
    if m.severity == .error then return .error s!"elaborating the statements failed: {(← m.toString).trimRight}"
  let stmts := localConstants r.env
  for c in stmts do
    if usesSorryAx c.type then return .error s!"the statement of {c.name} uses sorryAx"
    if let .defnInfo v := c then
      if usesSorryAx v.value then return .error s!"the definition {c.name} uses sorryAx"
  -- 2.–4. kernel check and audit of the stored declarations
  let (stored, parts) ← match kernel with
    | .ok (.ok x) => pure x
    | .ok (.error e) => return .error e
    | .error ex => return .error s!"re-checking the cached proofs failed: {ex}"
  -- the stored declarations state exactly what the source states now
  if let .error e := matchStatements stmts stored then return .error e
  return .ok (("statements (elaborated now, alongside the kernel check)", tS) :: parts)

end DomainC.Verified.ProofCache
