import DomainC.IR.Json
import DomainC.Backend.Ident
import DomainC.Backend.TSApi
import DomainC.Verification.Gate
/-!
# TypeScript backend for the typed IR (D09, ADR-0014)

Input: type-checked `IR.Def`s (never untyped IR). Output: one strict,
dependency-free TypeScript module of pure functions.

* `nat` ↦ branded `Nat` (a `bigint` known to be ≥ 0), `int` ↦ `bigint`;
  Nat subtraction is the saturating `natSub` helper (Lean semantics).
* `prod` ↦ `readonly [A, B]`, `sum`/`option`/`result` ↦ tagged unions,
  `enum` ↦ union of string literals, `unit` ↦ `null`.
* `let` and case analyses become `const` declarations and `if` blocks;
  generated functions never mutate their inputs.
* Each entry gets `decode…Arg` / `encode…Result` for the JSON shapes in
  `DomainC.IR.Value` (bigints as decimal strings), so external input is
  validated (negative or malformed Nat rejected) before reaching logic.

Not formally verified: `backend`/`emission` stay `not_verified`.
-/
namespace DomainC.Backend.IRTS
open DomainC.IR

def q (s : String) : String := "\"" ++ s ++ "\""

partial def tyTS : Ty → String
  | .bool => "boolean"
  | .unit => "null"
  | .nat => "Nat"
  | .int => "bigint"
  | .enum _ cs => if cs.isEmpty then "never" else " | ".intercalate (cs.map q)
  | .prod a b => s!"readonly [{tyTS a}, {tyTS b}]"
  | .sum a b => s!"Sum<{tyTS a}, {tyTS b}>"
  | .option a => s!"Option<{tyTS a}>"
  | .result e a => s!"Result<{tyTS a}, {tyTS e}>"
  | ty@(.named _ fs t) =>
    if ty.isVariant then tyTS t  -- #82: a variant is its nested sum
    else match t.components fs.length with
    | some cs => "{ " ++ "; ".intercalate ((fs.zip cs).map fun (f, c) => s!"readonly {f}: {tyTS c}") ++ " }"
    | none => "never"
  | .list a => s!"ReadonlyArray<{tyTS a}>"

partial def checkTy : Ty → Except String Unit
  | .enum n cs => do
    for c in cs do checkIdent s!"constructor of {n}" c
    checkDistinct s!"constructor of {n}" cs
  | .prod a b | .sum a b | .result a b => do checkTy a; checkTy b
  | .option a | .list a => checkTy a
  | ty@(.named n fs t) => do
    for f in fs do checkIdent s!"{if ty.isVariant then "constructor" else "field"} of {n}" f
    checkDistinct s!"field of {n}" fs
    if ty.isVariant then checkTy t
    else
      let some cs := t.components fs.length | throw s!"record {n} does not match its fields"
      for c in cs do checkTy c
  | _ => pure ()

structure St where
  fresh : Nat := 0
  lines : Array String := #[]
  indent : Nat := 1
  /-- Emitted helper functions: (ts name, source). -/
  fns : Array (String × String) := #[]
  /-- Which IR function (name, signature, body) owns each TS name. -/
  owners : Array (String × (String × Ty × Ty × UExpr)) := #[]
  /-- Decoder/encoder functions keyed by type. -/
  codecs : Array (Ty × Nat) := #[]
  codecSrc : Array String := #[]

abbrev M := StateT St (Except String)

def emitLine (s : String) : M Unit :=
  modify fun st => { st with lines := st.lines.push ("".pushn ' ' (2 * st.indent) ++ s) }

def freshVar : M String := do
  let st ← get
  set { st with fresh := st.fresh + 1 }
  return s!"v{st.fresh}"

def bindConst (ty : Ty) (rhs : String) : M String := do
  let x ← freshVar
  emitLine s!"const {x}: {tyTS ty} = {rhs};"
  return x

/-- Bind a user-visible variable (`let`, case binders) that the body may not
read; `void x;` keeps `noUnusedLocals` satisfied without changing meaning. -/
def bindUser (ty : Ty) (rhs : String) : M String := do
  let x ← bindConst ty rhs
  emitLine s!"void {x};"
  return x

/-- Run `k` as a nested block; returns its lines and result expression. -/
def block (k : M String) : M (Array String × String) := do
  let saved := (← get).lines
  modify fun st => { st with lines := #[], indent := st.indent + 1 }
  let r ← k
  let inner := (← get).lines
  modify fun st => { st with lines := saved, indent := st.indent - 1 }
  return (inner, r)

def emitBranch (resVar : String) (head : String) (b₁ : Array String × String)
    (b₂ : Array String × String) : M Unit := do
  emitLine s!"{head} \{"
  modify fun st => { st with lines := st.lines ++ b₁.1 }
  emitLine s!"  {resVar} = {b₁.2};"
  emitLine "} else {"
  modify fun st => { st with lines := st.lines ++ b₂.1 }
  emitLine s!"  {resVar} = {b₂.2};"
  emitLine "}"

/-- Names defined by the prelude or generated per module; user functions
must not take them. -/
def generatedNames : List String :=
  ["ok", "err", "toNat", "natAdd", "natSub", "natMul", "natDiv", "natMod", "decodeNat", "decodeInt", "field",
   "tagOf", "Nat", "Option", "Sum", "Result", "DECIMAL", "arg", "hasOwn", "exactKeys"]

/-- `v<n>`, `dec<n>`, `enc<n>` and `decode_…`/`encode_…` are generated names. -/
def isGeneratedPattern (n : String) : Bool :=
  let digitsAfter (p : String) := n.startsWith p && n.length > p.length && (n.drop p.length).all Char.isDigit
  digitsAfter "v" || digitsAfter "dec" || digitsAfter "enc" ||
    n.startsWith "decode_" || n.startsWith "encode_"

/-- Mangle a stable IR id (`A.b.c`) to a TS function name (`A_b_c`).
Only ASCII letters, digits and `_` survive; anything else is rejected. -/
def tsName (id : String) : Except String String := do
  let n := id.map fun c => if c == '.' then '_' else c
  let ok := match n.toList with
    | c :: cs => c.isAlpha && c.toNat < 128 && cs.all fun d => (d.isAlphanum || d == '_') && d.toNat < 128
    | [] => false
  unless ok do throw s!"IR id '{id}' cannot be mapped to a TypeScript identifier"
  if tsReserved.contains n || generatedNames.contains n || isGeneratedPattern n then
    throw s!"IR id '{id}' maps to reserved or generated name '{n}'"
  return n

/-- Index expression for component `i` of an `n`-component right-nested tuple. -/
def compAccess (base : String) : Nat → Nat → String
  | _, 0 | _, 1 => base
  | 0, _ => s!"{base}[0]"
  | i + 1, n + 1 => compAccess s!"{base}[1]" i n

/-- Nested tuple literal from field reads of a record value. -/
def tupleOf (base : String) : List String → String
  | [] => "null"
  | [f] => s!"{base}.{f}"
  | f :: fs => s!"[{base}.{f}, {tupleOf base fs}]"

def binTS {a b c : Ty} : BinOp a b c → String → String → String
  | .natAdd, x, y => s!"natAdd({x}, {y})"
  | .natSub, x, y => s!"natSub({x}, {y})"
  | .natMul, x, y => s!"natMul({x}, {y})"
  | .natDiv, x, y => s!"natDiv({x}, {y})"
  | .natMod, x, y => s!"natMod({x}, {y})"
  | .natEq, x, y | .intEq, x, y | .boolEq, x, y => s!"({x} === {y})"
  | .natLt, x, y | .intLt, x, y => s!"({x} < {y})"
  | .natLe, x, y | .intLe, x, y => s!"({x} <= {y})"
  | .intAdd, x, y => s!"({x} + {y})"
  | .intSub, x, y => s!"({x} - {y})"
  | .intMul, x, y => s!"({x} * {y})"
  | .and, x, y => s!"({x} && {y})"
  | .or, x, y => s!"({x} || {y})"

def unTS {a b : Ty} : UnOp a b → String → String
  | .not, x => s!"(!{x})"
  | .intNeg, x => s!"(-{x})"
  | .natToInt, x => s!"({x} as bigint)"

mutual
partial def go {Γ : Ctx} {τ : Ty} (names : List String) : Expr Γ τ → M String
  | .var x => pure ((names[x.toNat]?).getD "undefined")
  | .litBool b => pure (if b then "true" else "false")
  | .litNat n => pure s!"({n}n as Nat)"
  | .litInt i => pure (if i < 0 then s!"(-{i.natAbs}n)" else s!"{i.natAbs}n")
  | .unit => pure "null"
  | @Expr.enumLit _ _ cs i => pure (q ((cs[i.val]?).getD ""))
  | .enumEq a b => do return s!"({← go names a} === {← go names b})"
  | @Expr.let_ _ σ _ e b => do
    let v ← go names e
    let x ← bindUser σ v
    go (x :: names) b
  | .ite c t f => do
    let cv ← go names c
    let r ← freshVar
    emitLine s!"let {r}: {tyTS τ};"
    let bt ← block (go names t)
    let bf ← block (go names f)
    emitBranch r s!"if ({cv})" bt bf
    return r
  | .bin op a b => do return binTS op (← go names a) (← go names b)
  | .un op a => do return unTS op (← go names a)
  | @Expr.pair _ a b x y => do
    let xv ← go names x
    let yv ← go names y
    bindConst (.prod a b) s!"[{xv}, {yv}]"
  | .fst p => do return s!"{← go names p}[0]"
  | .snd p => do return s!"{← go names p}[1]"
  | @Expr.inl _ a b x => do bindConst (.sum a b) s!"\{ _tag: \"Inl\", value: {← go names x} }"
  | @Expr.inr _ b a x => do bindConst (.sum a b) s!"\{ _tag: \"Inr\", value: {← go names x} }"
  | .none a => bindConst (.option a) "{ _tag: \"None\" }"
  | @Expr.some _ a x => do bindConst (.option a) s!"\{ _tag: \"Some\", value: {← go names x} }"
  | @Expr.ok _ a e x => do bindConst (.result e a) s!"\{ _tag: \"Ok\", value: {← go names x} }"
  | @Expr.err _ e a x => do bindConst (.result e a) s!"\{ _tag: \"Error\", error: {← go names x} }"
  | @Expr.caseSum _ a b _ s l r => do
    let sv ← bindConst (.sum a b) (← go names s)
    let res ← freshVar
    emitLine s!"let {res}: {tyTS τ};"
    let bl ← block (do let x ← bindUser a s!"{sv}.value"; go (x :: names) l)
    let br ← block (do let x ← bindUser b s!"{sv}.value"; go (x :: names) r)
    emitBranch res s!"if ({sv}._tag === \"Inl\")" bl br
    return res
  | @Expr.caseOption _ a _ o n s => do
    let ov ← bindConst (.option a) (← go names o)
    let res ← freshVar
    emitLine s!"let {res}: {tyTS τ};"
    let bs ← block (do let x ← bindUser a s!"{ov}.value"; go (x :: names) s)
    let bn ← block (go names n)
    emitBranch res s!"if ({ov}._tag === \"Some\")" bs bn
    return res
  | @Expr.caseResult _ e a _ r be ba => do
    let rv ← bindConst (.result e a) (← go names r)
    let res ← freshVar
    emitLine s!"let {res}: {tyTS τ};"
    let bo ← block (do let x ← bindUser a s!"{rv}.value"; go (x :: names) ba)
    let bErr ← block (do let x ← bindUser e s!"{rv}.error"; go (x :: names) be)
    emitBranch res s!"if ({rv}._tag === \"Ok\")" bo bErr
    return res
  | .nil a => bindConst (.list a) "[]"
  | @Expr.cons _ a x xs => do
    let xv ← go names x
    let xsv ← go names xs
    bindConst (.list a) s!"[{xv}, ...{xsv}]"
  | @Expr.foldl _ a b step init xs => do
    let xsv ← go names xs
    let acc ← freshVar
    emitLine s!"let {acc}: {tyTS b} = {← go names init};"
    let x := "_" ++ (← freshVar)
    emitLine s!"for (const {x} of {xsv}) \{"
    let (body, r) ← block (go (x :: acc :: names) step)
    modify fun st => { st with lines := st.lines ++ body }
    emitLine s!"  {acc} = {r};"
    emitLine "}"
    return acc
  | @Expr.wrap _ n fs t x => do
    if (Ty.named n fs t).isVariant then return ← go names x  -- #82: transparent
    -- a record without fields does not read its payload (`void` it)
    let xv ← if fs.isEmpty then bindUser t (← go names x) else bindConst t (← go names x)
    let fields := (List.range fs.length).zip fs |>.map fun (i, f) => s!"{f}: {compAccess xv i fs.length}"
    bindConst (.named n fs t) ("{ " ++ ", ".intercalate fields ++ " }")
  | @Expr.unwrap _ n fs t x => do
    if (Ty.named n fs t).isVariant then return ← go names x  -- #82: transparent
    let ov ← go names x
    bindConst t (tupleOf ov fs)
  | @Expr.call _ σ ρ name body arg => do
    let fn ← StateT.lift (tsName name)
    let av ← go names arg
    -- Distinct IR names / bodies must never share one TS function.
    -- Bodies erase to call-by-reference IR, so this comparison is linear.
    let key := (name, σ, ρ, body.erase)
    match (← get).owners.find? (·.1 == fn) with
    | some (_, k) =>
      unless k == key do
        throw s!"name collision: IR function '{name}' maps to TS '{fn}', which is already used by a different definition"
    | none =>
      modify fun st => { st with owners := st.owners.push (fn, key) }
      let src ← fnSource false fn σ ρ body
      modify fun st => { st with fns := st.fns.push (fn, src) }
    return s!"{fn}({av})"

partial def fnSource (exported : Bool) (fn : String) (σ ρ : Ty) (body : Expr [σ] ρ) : M String := do
  let st ← get
  set { st with lines := #[], indent := 1, fresh := 0 }
  let r ← go ["_arg"] body
  let ls := (← get).lines
  modify fun s => { s with lines := st.lines, indent := st.indent, fresh := st.fresh }
  let head := s!"{if exported then "export " else ""}function {fn}(_arg: {tyTS σ}): {tyTS ρ} \{"
  return "\n".intercalate ([head] ++ ls.toList ++ [s!"  return {r};", "}"])
end

/-! ## JSON codecs (generated per type) -/

partial def codecIdx (τ : Ty) : M Nat := do
  if let some (_, i) := (← get).codecs.find? (·.1 == τ) then return i
  let i := (← get).codecs.size
  modify fun st => { st with codecs := st.codecs.push (τ, i) }
  let T := tyTS τ
  let (dec, enc) ← match τ with
    | .bool => pure ("return typeof j === \"boolean\" ? ok(j) : err(\"expected boolean\");", "return v;")
    | .unit => pure ("return j === null ? ok(null) : err(\"expected null\");", "return null;")
    | .nat => pure ("return decodeNat(j);", "return { $nat: v.toString() };")
    | .int => pure ("return decodeInt(j);", "return { $int: v.toString() };")
    | .enum _ cs =>
      let tests := " || ".intercalate (cs.map fun c => s!"j === {q c}")
      pure (s!"return typeof j === \"string\" && ({if cs.isEmpty then "false" else tests}) ? ok(j as {T}) : err(\"bad enum value\");", "return v;")
    | .prod a b => do
      let ia ← codecIdx a
      let ib ← codecIdx b
      pure (s!"if (!Array.isArray(j) || j.length !== 2) return err(\"expected pair\");\n  const a = dec{ia}(j[0] as unknown); if (a._tag === \"Error\") return a;\n  const b = dec{ib}(j[1] as unknown); if (b._tag === \"Error\") return b;\n  return ok([a.value, b.value] as const);",
            s!"return [enc{ia}(v[0]), enc{ib}(v[1])];")
    | .sum a b => do
      let ia ← codecIdx a
      let ib ← codecIdx b
      pure (s!"const t = tagOf(j);\n  if (t === \"Inl\" && exactKeys(j, [\"_tag\", \"value\"])) \{ const x = dec{ia}(field(j, \"value\")); return x._tag === \"Ok\" ? ok(\{ _tag: \"Inl\", value: x.value }) : x; }\n  if (t === \"Inr\" && exactKeys(j, [\"_tag\", \"value\"])) \{ const x = dec{ib}(field(j, \"value\")); return x._tag === \"Ok\" ? ok(\{ _tag: \"Inr\", value: x.value }) : x; }\n  return err(\"bad sum\");",
            s!"return v._tag === \"Inl\" ? \{ _tag: \"Inl\", value: enc{ia}(v.value) } : \{ _tag: \"Inr\", value: enc{ib}(v.value) };")
    | .option a => do
      let ia ← codecIdx a
      pure (s!"const t = tagOf(j);\n  if (t === \"None\" && exactKeys(j, [\"_tag\"])) return ok(\{ _tag: \"None\" });\n  if (t === \"Some\" && exactKeys(j, [\"_tag\", \"value\"])) \{ const x = dec{ia}(field(j, \"value\")); return x._tag === \"Ok\" ? ok(\{ _tag: \"Some\", value: x.value }) : x; }\n  return err(\"bad option\");",
            s!"return v._tag === \"None\" ? \{ _tag: \"None\" } : \{ _tag: \"Some\", value: enc{ia}(v.value) };")
    | .named _ _ _ => pure ("", "")
    | .list a => do
      let ia ← codecIdx a
      pure (s!"if (!Array.isArray(j)) return err(\"expected array\");\n  const out: Array<{tyTS a}> = [];\n  for (const x of j) \{ const d = dec{ia}(x as unknown); if (d._tag === \"Error\") return d; out.push(d.value); }\n  return ok(out);",
            s!"return v.map((x) => enc{ia}(x));")
    | .result e a => do
      let ie ← codecIdx e
      let ia ← codecIdx a
      pure (s!"const t = tagOf(j);\n  if (t === \"Ok\" && exactKeys(j, [\"_tag\", \"value\"])) \{ const x = dec{ia}(field(j, \"value\")); return x._tag === \"Ok\" ? ok(\{ _tag: \"Ok\", value: x.value }) : x; }\n  if (t === \"Error\" && exactKeys(j, [\"_tag\", \"error\"])) \{ const x = dec{ie}(field(j, \"error\")); return x._tag === \"Ok\" ? ok(\{ _tag: \"Error\", error: x.value }) : x; }\n  return err(\"bad result\");",
            s!"return v._tag === \"Ok\" ? \{ _tag: \"Ok\", value: enc{ia}(v.value) } : \{ _tag: \"Error\", error: enc{ie}(v.error) };")
  let (dec, enc) ← match τ with
    | ty@(.named _ _ t) =>
      if ty.isVariant then do
        let k ← codecIdx t
        pure (s!"return dec{k}(j);", s!"return enc{k}(v);")
      else
      let .named _ fs t := ty | pure (dec, enc)
      do
      let some cs := t.components fs.length | throw "record does not match its fields"
      let idxs ← cs.mapM codecIdx
      let keys := ", ".intercalate (fs.map q)
      let decs := (fs.zip idxs).map fun (f, k) => s!"  const f_{f} = dec{k}(field(j, {q f})); if (f_{f}._tag === \"Error\") return f_{f};"
      let obj := ", ".intercalate (fs.map fun f => s!"{f}: f_{f}.value")
      let encs := ", ".intercalate ((fs.zip idxs).map fun (f, k) => s!"{f}: enc{k}(v.{f})")
      pure (s!"if (!exactKeys(j, [{keys}])) return err(\"bad record\");\n" ++ "\n".intercalate decs ++ s!"\n  return ok(\{ {obj} });",
            s!"return \{ {encs} };")
    | _ => pure (dec, enc)
  let noPayload := τ == .unit || (match τ with | .named _ [] _ => true | _ => false)
  let src := s!"export function dec{i}(j: unknown): Result<{T}, string> \{\n  {dec}\n}\nexport function enc{i}({if noPayload then "_v" else "v"}: {T}): unknown \{\n  {enc}\n}"
  modify fun st => { st with codecSrc := st.codecSrc.push src }
  return i

def prelude : String := "export type Result<T, E> =
  | { readonly _tag: \"Ok\"; readonly value: T }
  | { readonly _tag: \"Error\"; readonly error: E };
export type Option<T> = { readonly _tag: \"None\" } | { readonly _tag: \"Some\"; readonly value: T };
export type Sum<A, B> = { readonly _tag: \"Inl\"; readonly value: A } | { readonly _tag: \"Inr\"; readonly value: B };
/** A bigint statically known to be non-negative (Lean Nat). Construct with `toNat`. */
export type Nat = bigint & { readonly __brand: \"Nat\" };

export function ok<T>(value: T): Result<T, never> {
  return { _tag: \"Ok\", value };
}
export function err<E>(error: E): Result<never, E> {
  return { _tag: \"Error\", error };
}
export function toNat(x: bigint): Result<Nat, \"negative\"> {
  return x >= 0n ? ok(x as Nat) : err(\"negative\");
}
export function natAdd(a: Nat, b: Nat): Nat {
  return (a + b) as Nat;
}
/** Lean Nat subtraction: saturates at zero. */
export function natSub(a: Nat, b: Nat): Nat {
  return (a >= b ? a - b : 0n) as Nat;
}
export function natMul(a: Nat, b: Nat): Nat {
  return (a * b) as Nat;
}
/** Lean Nat division: truncating, x / 0 = 0. */
export function natDiv(a: Nat, b: Nat): Nat {
  return (b === 0n ? 0n : a / b) as Nat;
}
/** Lean Nat remainder: x % 0 = x. */
export function natMod(a: Nat, b: Nat): Nat {
  return (b === 0n ? a : a % b) as Nat;
}
const DECIMAL = /^(0|-?[1-9][0-9]*)$/;
export function decodeInt(j: unknown): Result<bigint, string> {
  if (!exactKeys(j, [\"$int\"])) return err(\"expected {\\\"$int\\\": decimal string}\");
  const s = field(j, \"$int\");
  return typeof s === \"string\" && DECIMAL.test(s) ? ok(BigInt(s)) : err(\"expected {\\\"$int\\\": decimal string}\");
}
export function decodeNat(j: unknown): Result<Nat, string> {
  if (!exactKeys(j, [\"$nat\"])) return err(\"expected {\\\"$nat\\\": decimal string}\");
  const s = field(j, \"$nat\");
  if (typeof s !== \"string\" || !DECIMAL.test(s)) return err(\"expected {\\\"$nat\\\": decimal string}\");
  const n = toNat(BigInt(s));
  return n._tag === \"Ok\" ? n : err(\"negative Nat\");
}
export function hasOwn(j: unknown, k: string): boolean {
  return typeof j === \"object\" && j !== null && !Array.isArray(j) && Object.prototype.hasOwnProperty.call(j, k);
}
export function field(j: unknown, k: string): unknown {
  return hasOwn(j, k) ? (j as Record<string, unknown>)[k] : undefined;
}
/** True iff `j` is a plain object whose own keys are exactly `keys`. */
export function exactKeys(j: unknown, keys: ReadonlyArray<string>): boolean {
  if (typeof j !== \"object\" || j === null || Array.isArray(j)) return false;
  const own = Object.keys(j);
  return own.length === keys.length && keys.every((k) => hasOwn(j, k));
}
export function tagOf(j: unknown): unknown {
  return field(j, \"_tag\");
}"

/-- Emit a module for the given entry definitions, with the façade's names. -/
def emitModuleWithInfo (v : DomainC.Verification.VerifiedIR) : Except String (String × TSApi.Info) := do
  let moduleName := v.entry
  let defs := v.defs
  for d in defs do checkTy d.param; checkTy d.result
  let act : M (List String) := do
    let mut entries := []
    for d in defs.filter (·.export_) do
      let fn ← StateT.lift (tsName d.id)
      let key := (d.id, d.param, d.result, d.body.erase)
      if let some (_, k) := (← get).owners.find? (·.1 == fn) then
        unless k == key do
          throw s!"name collision: entry '{d.id}' maps to TS '{fn}', already used by a different definition"
      modify fun st => { st with owners := (st.owners.filter (·.1 != fn)).push (fn, key) }
      let src ← fnSource true fn d.param d.result d.body
      modify fun st => { st with fns := st.fns.filter (·.1 != fn) |>.push (fn, src) }
      let ip ← codecIdx d.param
      let ir ← codecIdx d.result
      entries := entries ++ [s!"/** Decode a JSON argument for {fn}; rejects malformed or negative Nat input. */\nexport function decode_{fn}_arg(j: unknown): Result<{tyTS d.param}, string> \{\n  return dec{ip}(j);\n}\nexport function encode_{fn}_result(v: {tyTS d.result}): unknown \{\n  return enc{ir}(v);\n}"]
    return entries
  let (entries, st) ← act.run {}
  let header := s!"// Generated by domainc from IR module {moduleName}. Do not edit.\n// Verification status: ir, backend and emission are NOT formally verified.\n// Semantics reference: DomainC.IR.Expr.eval (Lean)."
  let longs ← defs.filter (·.export_) |>.mapM (tsName ·.id)
  let (api, info) := TSApi.emitWithInfo "Nat" (tsReserved ++ generatedNames ++ longs) isGeneratedPattern defs
    fun d arg => s!"{d.id.map fun c => if c == '.' then '_' else c}({arg})"
  let parts := [header, prelude] ++ (st.fns.toList.map (·.2)) ++ st.codecSrc.toList ++ entries ++ api
  return ("\n\n".intercalate parts ++ "\n", info)

def emitModule (v : DomainC.Verification.VerifiedIR) : Except String String :=
  (·.1) <$> emitModuleWithInfo v

end DomainC.Backend.IRTS
