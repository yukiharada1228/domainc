import DomainC.IR.Untyped
/-!
# Idiomatic TypeScript API façade (#84)

Both TypeScript backends export each entry point under its long, mangled
name with a single (right-nested tuple) argument; that wire form is what the
codecs and differential harnesses use. This module adds, on top, an API for
application code:

* `export type` aliases for every record (`Ty.named`) and enum reachable from
  an exported signature, named by the last component of the Lean name
  (`Domain.Subscription.Sub` ↦ `Sub`; the mangled full name on a clash);
* one function per exported definition, named by the last component of its
  Lean name, taking the Lean parameters positionally with their Lean names
  (`decide(s: Sub, c: Command)`); constants become `export const`.

The façade only re-packs arguments and calls the generated function; it
contributes no semantics. Its text is printing, like the rest of the
emission, and is NOT verified (ADR-0030).
-/
namespace DomainC.Backend.TSApi
open DomainC.IR

def lastComp (s : String) : String := ((s.splitOn ".").getLast?).getD s
def mangle (s : String) : String := s.map fun c => if c == '.' then '_' else c

def isIdent (n : String) : Bool :=
  match n.toList with
  | c :: cs => (c.isAlpha || c == '_') && c.toNat < 128 && cs.all fun d => (d.isAlphanum || d == '_') && d.toNat < 128
  | [] => false

/-- TypeScript reserved words and globals that the façade must not shadow. -/
def tsKeywords : List String :=
  ["break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do",
   "else", "enum", "export", "extends", "false", "finally", "for", "function", "if", "import", "in",
   "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true", "try",
   "typeof", "var", "void", "while", "with", "as", "implements", "interface", "let", "package",
   "private", "protected", "public", "static", "yield", "any", "boolean", "number", "string",
   "symbol", "type", "from", "of", "await", "async", "undefined", "never", "unknown", "object",
   "bigint", "Array", "ReadonlyArray", "Object", "BigInt", "Error", "JSON", "Math", "Record",
   "arguments", "eval"]

/-- Records and enums reachable from a type, dependencies first. -/
partial def userTypes : Ty → List Ty
  | t@(.enum _ _) => [t]
  | t@(.named _ cs inner) =>
    if t.isVariant then
      ((inner.alternatives cs.length).getD []).flatMap (fun l => match l with
        | .named _ _ li => userTypes li
        | _ => []) ++ [t]
    else userTypes inner ++ [t]
  | .prod a b | .sum a b | .result a b => userTypes a ++ userTypes b
  | .option a | .list a => userTypes a
  | _ => []

/-- A variant's constructors with their (field name, type) lists. -/
def variantCtors : Ty → List (String × List (String × Ty))
  | .named _ cs inner =>
    let leaves := (inner.alternatives cs.length).getD []
    (cs.zip leaves).map fun (c, l) => match l with
      | .named _ fs li => (c, fs.zip ((li.components fs.length).getD []))
      | _ => (c, [])
  | _ => []

/-- Discriminant field of a variant's API type (`kind`, or `_kind` when a
constructor has a field named `kind`). -/
def tagField (t : Ty) : String :=
  let used := (variantCtors t).flatMap (·.2.map (·.1))
  let cands := ["kind", "_kind", "__kind", "kind_", "_tag_kind"]
  (cands.find? (!used.contains ·)).getD "domaincKind"

partial def hasVariant : Ty → Bool
  | t@(.named _ _ inner) => t.isVariant || hasVariant inner
  | .prod a b | .sum a b | .result a b => hasVariant a || hasVariant b
  | .option a | .list a => hasVariant a
  | _ => false

/-- Descriptor of the API ↔ runtime conversion (only for signatures that
mention a variant). -/
partial def apiDesc : Ty → String
  | .prod a b => s!"\{ k: \"prod\", a: {apiDesc a}, b: {apiDesc b} }"
  | .sum a b => s!"\{ k: \"sum\", a: {apiDesc a}, b: {apiDesc b} }"
  | .option a => s!"\{ k: \"option\", a: {apiDesc a} }"
  | .result e a => s!"\{ k: \"result\", e: {apiDesc e}, a: {apiDesc a} }"
  | .list a => s!"\{ k: \"list\", a: {apiDesc a} }"
  | t@(.named _ fs inner) =>
    if t.isVariant then
      let alts := (variantCtors t).map fun (_, flds) =>
        "{ k: \"rec\", fs: [" ++ ", ".intercalate (flds.map fun (f, _) => "\"" ++ f ++ "\"") ++ "], cs: [" ++
          ", ".intercalate (flds.map fun (_, ft) => apiDesc ft) ++ "] }"
      "{ k: \"var\", tag: \"" ++ tagField t ++ "\", cs: [" ++ ", ".intercalate ((variantCtors t).map fun (c, _) => "\"" ++ c ++ "\"") ++
        "], alts: [" ++ ", ".intercalate alts ++ "] }"
    else
      let cs := (inner.components fs.length).getD []
      "{ k: \"rec\", fs: [" ++ ", ".intercalate (fs.map fun f => "\"" ++ f ++ "\"") ++ "], cs: [" ++ ", ".intercalate (cs.map apiDesc) ++ "] }"
  | _ => "{ k: \"p\" }"

/-- Runtime support for variant conversion; `tuples` selects the backend's
record representation (verified: right-nested tuples; default: objects). -/
def apiRuntime (tuples : Bool) : String :=
  "export type ApiDesc =\n" ++
  "  | { readonly k: \"p\" } | { readonly k: \"prod\" | \"sum\"; readonly a: ApiDesc; readonly b: ApiDesc }\n" ++
  "  | { readonly k: \"option\" | \"list\"; readonly a: ApiDesc } | { readonly k: \"result\"; readonly e: ApiDesc; readonly a: ApiDesc }\n" ++
  "  | { readonly k: \"rec\"; readonly fs: ReadonlyArray<string>; readonly cs: ReadonlyArray<ApiDesc> }\n" ++
  "  | { readonly k: \"var\"; readonly tag: string; readonly cs: ReadonlyArray<string>; readonly alts: ReadonlyArray<ApiDesc> };\n" ++
  s!"const API_RECORD_TUPLES = {if tuples then "true" else "false"};\n" ++
  "function apiTag(t: string, v: unknown): { _tag: string; value?: unknown; error?: unknown } { void t; return v as { _tag: string; value?: unknown; error?: unknown }; }\n" ++
  "/** Application value -> backend runtime value (variants as nested sums). Not verified. */\n" ++
  "export function apiIn(d: ApiDesc, v: unknown): unknown {\n" ++
  "  switch (d.k) {\n" ++
  "    case \"p\": return v;\n" ++
  "    case \"prod\": { const t = v as readonly [unknown, unknown]; return [apiIn(d.a, t[0]), apiIn(d.b, t[1])]; }\n" ++
  "    case \"sum\": { const o = apiTag(\"sum\", v); return { _tag: o._tag, value: apiIn(o._tag === \"Inl\" ? d.a : d.b, o.value) }; }\n" ++
  "    case \"option\": { const o = apiTag(\"option\", v); return o._tag === \"None\" ? { _tag: \"None\" } : { _tag: \"Some\", value: apiIn(d.a, o.value) }; }\n" ++
  "    case \"result\": { const o = apiTag(\"result\", v); return o._tag === \"Ok\" ? { _tag: \"Ok\", value: apiIn(d.a, o.value) } : { _tag: \"Error\", error: apiIn(d.e, o.error) }; }\n" ++
  "    case \"list\": return (v as readonly unknown[]).map((x) => apiIn(d.a, x));\n" ++
  "    case \"rec\": {\n" ++
  "      const o = v as Record<string, unknown>;\n" ++
  "      const xs = d.fs.map((f, i) => apiIn(d.cs[i] as ApiDesc, o[f]));\n" ++
  "      if (!API_RECORD_TUPLES) { const out: Record<string, unknown> = {}; d.fs.forEach((f, i) => { out[f] = xs[i]; }); return out; }\n" ++
  "      const nest = (ys: unknown[]): unknown => ys.length === 0 ? null : ys.length === 1 ? ys[0] : [ys[0], nest(ys.slice(1))];\n" ++
  "      return nest(xs);\n" ++
  "    }\n" ++
  "    case \"var\": {\n" ++
  "      const o = v as Record<string, unknown>;\n" ++
  "      const i = d.cs.indexOf(o[d.tag] as string);\n" ++
  "      if (i < 0) throw new Error(`unknown ${d.tag}: ${String(o[d.tag])}`);\n" ++
  "      const inj = (j: number, n: number, x: unknown): unknown => n === 1 ? x : j === 0 ? { _tag: \"Inl\", value: x } : { _tag: \"Inr\", value: inj(j - 1, n - 1, x) };\n" ++
  "      return inj(i, d.cs.length, apiIn(d.alts[i] as ApiDesc, o));\n" ++
  "    }\n" ++
  "  }\n" ++
  "}\n" ++
  "/** Backend runtime value -> application value. Not verified. */\n" ++
  "export function apiOut(d: ApiDesc, v: unknown): unknown {\n" ++
  "  switch (d.k) {\n" ++
  "    case \"p\": return v;\n" ++
  "    case \"prod\": { const t = v as readonly [unknown, unknown]; return [apiOut(d.a, t[0]), apiOut(d.b, t[1])]; }\n" ++
  "    case \"sum\": { const o = apiTag(\"sum\", v); return { _tag: o._tag, value: apiOut(o._tag === \"Inl\" ? d.a : d.b, o.value) }; }\n" ++
  "    case \"option\": { const o = apiTag(\"option\", v); return o._tag === \"None\" ? { _tag: \"None\" } : { _tag: \"Some\", value: apiOut(d.a, o.value) }; }\n" ++
  "    case \"result\": { const o = apiTag(\"result\", v); return o._tag === \"Ok\" ? { _tag: \"Ok\", value: apiOut(d.a, o.value) } : { _tag: \"Error\", error: apiOut(d.e, o.error) }; }\n" ++
  "    case \"list\": return (v as readonly unknown[]).map((x) => apiOut(d.a, x));\n" ++
  "    case \"rec\": {\n" ++
  "      const out: Record<string, unknown> = {};\n" ++
  "      if (!API_RECORD_TUPLES) { const o = v as Record<string, unknown>; d.fs.forEach((f, i) => { out[f] = apiOut(d.cs[i] as ApiDesc, o[f]); }); return out; }\n" ++
  "      let cur = v;\n" ++
  "      d.fs.forEach((f, i) => {\n" ++
  "        if (i === d.fs.length - 1) { out[f] = apiOut(d.cs[i] as ApiDesc, cur); return; }\n" ++
  "        const t = cur as readonly [unknown, unknown]; out[f] = apiOut(d.cs[i] as ApiDesc, t[0]); cur = t[1];\n" ++
  "      });\n" ++
  "      return out;\n" ++
  "    }\n" ++
  "    case \"var\": {\n" ++
  "      let i = 0, n = d.cs.length, cur = v;\n" ++
  "      while (n > 1) { const s = apiTag(\"var\", cur); cur = s.value; if (s._tag === \"Inl\") break; i++; n--; }\n" ++
  "      const leaf = apiOut(d.alts[i] as ApiDesc, cur) as Record<string, unknown>;\n" ++
  "      return { [d.tag]: d.cs[i], ...leaf };\n" ++
  "    }\n" ++
  "  }\n" ++
  "}"

/-! ### JSON of the façade types (#165)

A façade value ↔ the wire JSON of the fixtures, driven by a descriptor of the
façade type. Shared by both backends (their façade types are the same, #115);
not verified (checked against the fixtures in e2e). -/

partial def jsonDesc : Ty → String
  | .nat => "{ k: \"nat\" }"
  | .int => "{ k: \"int\" }"
  | .bool => "{ k: \"bool\" }"
  | .unit => "{ k: \"unit\" }"
  | .enum _ cs => "{ k: \"enum\", cs: [" ++ ", ".intercalate (cs.map fun c => "\"" ++ c ++ "\"") ++ "] }"
  | .prod a b => s!"\{ k: \"prod\", a: {jsonDesc a}, b: {jsonDesc b} }"
  | .sum a b => s!"\{ k: \"sum\", a: {jsonDesc a}, b: {jsonDesc b} }"
  | .option a => s!"\{ k: \"option\", a: {jsonDesc a} }"
  | .result e a => s!"\{ k: \"result\", e: {jsonDesc e}, a: {jsonDesc a} }"
  | .list a => s!"\{ k: \"list\", a: {jsonDesc a} }"
  | t@(.named _ fs inner) =>
    if t.isVariant then
      let alts := (variantCtors t).map fun (_, flds) =>
        "{ k: \"rec\", fs: [" ++ ", ".intercalate (flds.map fun (f, _) => "\"" ++ f ++ "\"") ++ "], cs: [" ++
          ", ".intercalate (flds.map fun (_, ft) => jsonDesc ft) ++ "] }"
      "{ k: \"var\", tag: \"" ++ tagField t ++ "\", cs: [" ++ ", ".intercalate ((variantCtors t).map fun (c, _) => "\"" ++ c ++ "\"") ++
        "], alts: [" ++ ", ".intercalate alts ++ "] }"
    else
      let cs := (inner.components fs.length).getD []
      "{ k: \"rec\", fs: [" ++ ", ".intercalate (fs.map fun f => "\"" ++ f ++ "\"") ++ "], cs: [" ++ ", ".intercalate (cs.map jsonDesc) ++ "] }"

def jsonRuntime : String :=
  "type JsonDesc =\n" ++
  "  | { readonly k: \"nat\" | \"int\" | \"bool\" | \"unit\" } | { readonly k: \"enum\"; readonly cs: ReadonlyArray<string> }\n" ++
  "  | { readonly k: \"prod\" | \"sum\"; readonly a: JsonDesc; readonly b: JsonDesc } | { readonly k: \"option\" | \"list\"; readonly a: JsonDesc }\n" ++
  "  | { readonly k: \"result\"; readonly e: JsonDesc; readonly a: JsonDesc }\n" ++
  "  | { readonly k: \"rec\"; readonly fs: ReadonlyArray<string>; readonly cs: ReadonlyArray<JsonDesc> }\n" ++
  "  | { readonly k: \"var\"; readonly tag: string; readonly cs: ReadonlyArray<string>; readonly alts: ReadonlyArray<JsonDesc> };\n" ++
  "const JSON_DECIMAL = /^(0|-?[1-9][0-9]*)$/;\n" ++
  "function jsonObj(j: unknown, keys: ReadonlyArray<string>): Record<string, unknown> | undefined {\n" ++
  "  if (typeof j !== \"object\" || j === null || Array.isArray(j)) return undefined;\n" ++
  "  const o = j as Record<string, unknown>;\n" ++
  "  const ks = Object.keys(o);\n" ++
  "  return ks.length === keys.length && keys.every((k) => Object.prototype.hasOwnProperty.call(o, k)) ? o : undefined;\n" ++
  "}\n" ++
  "/** Façade value -> wire JSON (the fixtures' format). Not verified. */\n" ++
  "function jsonEnc(d: JsonDesc, v: unknown): unknown {\n" ++
  "  switch (d.k) {\n" ++
  "    case \"nat\": return { $nat: String(v) };\n" ++
  "    case \"int\": return { $int: String(v) };\n" ++
  "    case \"bool\": case \"enum\": return v;\n" ++
  "    case \"unit\": return null;\n" ++
  "    case \"prod\": { const t = v as readonly [unknown, unknown]; return [jsonEnc(d.a, t[0]), jsonEnc(d.b, t[1])]; }\n" ++
  "    case \"sum\": { const o = v as { _tag: string; value: unknown }; return { _tag: o._tag, value: jsonEnc(o._tag === \"Inl\" ? d.a : d.b, o.value) }; }\n" ++
  "    case \"option\": { const o = v as { _tag: string; value?: unknown }; return o._tag === \"None\" ? { _tag: \"None\" } : { _tag: \"Some\", value: jsonEnc(d.a, o.value) }; }\n" ++
  "    case \"result\": { const o = v as { _tag: string; value?: unknown; error?: unknown }; return o._tag === \"Ok\" ? { _tag: \"Ok\", value: jsonEnc(d.a, o.value) } : { _tag: \"Error\", error: jsonEnc(d.e, o.error) }; }\n" ++
  "    case \"list\": return (v as readonly unknown[]).map((x) => jsonEnc(d.a, x));\n" ++
  "    case \"rec\": { const o = v as Record<string, unknown>; const out: Record<string, unknown> = {}; d.fs.forEach((f, i) => { out[f] = jsonEnc(d.cs[i] as JsonDesc, o[f]); }); return out; }\n" ++
  "    case \"var\": {\n" ++
  "      const o = v as Record<string, unknown>;\n" ++
  "      const i = d.cs.indexOf(o[d.tag] as string);\n" ++
  "      const leaf = jsonEnc(d.alts[i] as JsonDesc, o);\n" ++
  "      const inj = (j: number, n: number, x: unknown): unknown => n === 1 ? x : j === 0 ? { _tag: \"Inl\", value: x } : { _tag: \"Inr\", value: inj(j - 1, n - 1, x) };\n" ++
  "      return inj(i, d.cs.length, leaf);\n" ++
  "    }\n" ++
  "  }\n" ++
  "}\n" ++
  "/** Wire JSON -> façade value; malformed input (extra keys, negative Nat, unknown tags) is an error. Not verified. */\n" ++
  "function jsonDec(d: JsonDesc, j: unknown): Result<unknown, string> {\n" ++
  "  const tagged = (field: string): [string, unknown] | undefined => { const o = jsonObj(j, [\"_tag\", field]); return o && typeof o._tag === \"string\" ? [o._tag, o[field]] : undefined; };\n" ++
  "  switch (d.k) {\n" ++
  "    case \"nat\": case \"int\": {\n" ++
  "      const key = d.k === \"nat\" ? \"$nat\" : \"$int\";\n" ++
  "      const o = jsonObj(j, [key]); const s = o?.[key];\n" ++
  "      if (typeof s !== \"string\" || !JSON_DECIMAL.test(s) || (d.k === \"nat\" && s.startsWith(\"-\"))) return err(`expected {\"${key}\": decimal string}`);\n" ++
  "      return ok(BigInt(s));\n" ++
  "    }\n" ++
  "    case \"bool\": return typeof j === \"boolean\" ? ok(j) : err(\"expected boolean\");\n" ++
  "    case \"unit\": return j === null ? ok(null) : err(\"expected null\");\n" ++
  "    case \"enum\": return typeof j === \"string\" && d.cs.includes(j) ? ok(j) : err(\"bad enum value\");\n" ++
  "    case \"prod\": {\n" ++
  "      if (!Array.isArray(j) || j.length !== 2) return err(\"expected pair\");\n" ++
  "      const a = jsonDec(d.a, j[0]); if (a._tag === \"Error\") return a;\n" ++
  "      const b = jsonDec(d.b, j[1]); if (b._tag === \"Error\") return b;\n" ++
  "      return ok([a.value, b.value]);\n" ++
  "    }\n" ++
  "    case \"sum\": {\n" ++
  "      const t = tagged(\"value\"); if (!t || (t[0] !== \"Inl\" && t[0] !== \"Inr\")) return err(\"bad sum\");\n" ++
  "      const x = jsonDec(t[0] === \"Inl\" ? d.a : d.b, t[1]); return x._tag === \"Error\" ? x : ok({ _tag: t[0], value: x.value });\n" ++
  "    }\n" ++
  "    case \"option\": {\n" ++
  "      const none = jsonObj(j, [\"_tag\"]); if (none && none._tag === \"None\") return ok({ _tag: \"None\" });\n" ++
  "      const t = tagged(\"value\"); if (!t || t[0] !== \"Some\") return err(\"bad option\");\n" ++
  "      const x = jsonDec(d.a, t[1]); return x._tag === \"Error\" ? x : ok({ _tag: \"Some\", value: x.value });\n" ++
  "    }\n" ++
  "    case \"result\": {\n" ++
  "      const okv = tagged(\"value\"); if (okv && okv[0] === \"Ok\") { const x = jsonDec(d.a, okv[1]); return x._tag === \"Error\" ? x : ok({ _tag: \"Ok\", value: x.value }); }\n" ++
  "      const e = tagged(\"error\"); if (e && e[0] === \"Error\") { const x = jsonDec(d.e, e[1]); return x._tag === \"Error\" ? x : ok({ _tag: \"Error\", error: x.value }); }\n" ++
  "      return err(\"bad result\");\n" ++
  "    }\n" ++
  "    case \"list\": {\n" ++
  "      if (!Array.isArray(j)) return err(\"expected array\");\n" ++
  "      const out: unknown[] = [];\n" ++
  "      for (const x of j) { const r = jsonDec(d.a, x); if (r._tag === \"Error\") return r; out.push(r.value); }\n" ++
  "      return ok(out);\n" ++
  "    }\n" ++
  "    case \"rec\": {\n" ++
  "      const o = jsonObj(j, d.fs); if (!o) return err(\"bad record\");\n" ++
  "      const out: Record<string, unknown> = {};\n" ++
  "      for (let i = 0; i < d.fs.length; i++) { const f = d.fs[i] as string; const r = jsonDec(d.cs[i] as JsonDesc, o[f]); if (r._tag === \"Error\") return r; out[f] = r.value; }\n" ++
  "      return ok(out);\n" ++
  "    }\n" ++
  "    case \"var\": {\n" ++
  "      let i = 0, n = d.cs.length, cur: unknown = j;\n" ++
  "      while (n > 1) {\n" ++
  "        const o = jsonObj(cur, [\"_tag\", \"value\"]);\n" ++
  "        if (!o || (o._tag !== \"Inl\" && o._tag !== \"Inr\")) return err(\"bad variant\");\n" ++
  "        cur = o.value; if (o._tag === \"Inl\") break; i++; n--;\n" ++
  "      }\n" ++
  "      const leaf = jsonDec(d.alts[i] as JsonDesc, cur); if (leaf._tag === \"Error\") return leaf;\n" ++
  "      return ok({ [d.tag]: d.cs[i], ...(leaf.value as Record<string, unknown>) });\n" ++
  "    }\n" ++
  "  }\n" ++
  "}"

def tyName : Ty → Option String
  | .enum n _ => some n
  | .named n _ _ => some n
  | _ => none

/-- Alias table: (type, TS alias name). Types whose Lean name is shared by a
structurally different type are left unaliased (printed inline). -/
def aliases (reserved : List String) (tys : List Ty) : List (Ty × String) := Id.run do
  let found := tys.eraseDups
  let unique := found.filter fun t => match tyName t with
    | some n => (found.filter fun u => tyName u == some n).length == 1
    | none => false
  let mut out : List (Ty × String) := []
  for t in unique do
    let some n := tyName t | continue
    let taken := fun (a : String) => reserved.contains a || tsKeywords.contains a || out.any (·.2 == a)
    let short := lastComp n
    if isIdent short && !taken short then out := out ++ [(t, short)]
    else
      let full := mangle n
      if isIdent full && !taken full then out := out ++ [(t, full)]
  return out

/-- TypeScript type in object form; `natT` is the backend's Nat type. -/
partial def apiTy (natT : String) (al : List (Ty × String)) (self : Option Ty := none) : Ty → String
  | t =>
    match (if some t == self then none else (al.find? (·.1 == t)).map (·.2)) with
    | some a => a
    | none =>
      let go := apiTy natT al none
      match t with
      | .bool => "boolean"
      | .unit => "null"
      | .nat => natT
      | .int => "bigint"
      | .enum _ cs => if cs.isEmpty then "never" else " | ".intercalate (cs.map fun c => "\"" ++ c ++ "\"")
      | .prod a b => s!"readonly [{go a}, {go b}]"
      | .sum a b => s!"\{ readonly _tag: \"Inl\"; readonly value: {go a} } | \{ readonly _tag: \"Inr\"; readonly value: {go b} }"
      | .option a => s!"\{ readonly _tag: \"None\" } | \{ readonly _tag: \"Some\"; readonly value: {go a} }"
      | .result e a => s!"Result<{go a}, {go e}>"
      | t'@(.named _ fs inner) =>
        if t'.isVariant then
          let tg := tagField t'
          " | ".intercalate ((variantCtors t').map fun (c, flds) =>
            "{ " ++ "; ".intercalate ((s!"readonly {tg}: \"{c}\"") :: flds.map fun (f, ft) => s!"readonly {f}: {go ft}") ++ " }")
        else
        match inner.components fs.length with
        | some cs => "{ " ++ "; ".intercalate ((fs.zip cs).map fun (f, c) => s!"readonly {f}: {go c}") ++ " }"
        | none => go inner
      | .list a => s!"ReadonlyArray<{go a}>"

def aliasDecls (natT : String) (al : List (Ty × String)) : List String :=
  al.map fun (t, a) => s!"export type {a} = {apiTy natT al (some t) t};"

/-- Right-nested argument tuple from parameter identifiers. -/
def nestArgs : List String → String
  | [] => "null"
  | [x] => x
  | x :: rest => s!"[{x}, {nestArgs rest}]"

/-- Names of the façade, for generators that build on it (ADR-0046). -/
structure Info where
  aliases : List (Ty × String) := []
  /-- Definition id ↦ façade function (or constant) name. -/
  fns : List (String × String) := []
  /-- Alias ↦ (encode function, decode function). -/
  codecs : List (String × String × String) := []
  deriving Inhabited

/-- The façade: aliases, then one function (or const) per exported definition.
`call d arg` is the backend's expression calling `d` on the wire argument
`arg`. Definitions whose short name is reserved, not an identifier, or
shared are skipped (their long-name export remains). -/
def emitWithInfo (natT : String) (reserved : List String) (bad : String → Bool) (defs : List Def)
    (call : Def → String → String) (tuples : Bool := false) : List String × Info := Id.run do
  let exported := defs.filter (·.export_)
  let al := (aliases reserved (exported.flatMap fun d => userTypes d.param ++ userTypes d.result)).filter (!bad ·.2)
  let shorts := exported.map (lastComp ·.id)
  let mut out : List String := []
  let mut used : List String := reserved ++ al.map (·.2) ++
    ["domaincApi", "ApiDesc", "API_RECORD_TUPLES", "apiTag", "apiIn", "apiOut", "JsonDesc", "JSON_DECIMAL", "jsonObj", "jsonEnc", "jsonDec"]
  let bad := fun (n : String) => bad n || n.startsWith "A_" || n.startsWith "R_" || n.startsWith "J_"
  let mut table : List String := []
  let mut fns : List (String × String) := []
  for d in exported do
    let some names := d.paramNames | continue
    let short := lastComp d.id
    if !isIdent short || tsKeywords.contains short || used.contains short || bad short ||
        (shorts.filter (· == short)).length > 1 then
      out := out ++ [s!"// API: no short name for {d.id} ('{short}' is reserved or ambiguous); use the long export."]
      continue
    let comps := if names.isEmpty then (if d.param == .unit then some [] else none) else d.param.components names.length
    let some cs := comps | continue
    let ids := (names.zip (List.range names.length)).map fun (n, i) =>
      if isIdent n && !tsKeywords.contains n && n != short && (names.filter (· == n)).length == 1 then n else s!"a{i}"
    let r := apiTy natT al none d.result
    let doc := s!"/** {d.id} (positional API over the generated function; not verified, ADR-0030). */"
    -- #82: signatures with variants convert between the API and runtime forms
    let conv := hasVariant d.param || hasVariant d.result
    let w := mangle d.id
    let body (arg : String) : String :=
      if conv then s!"apiOut(R_{w}, {w}(apiIn(A_{w}, {arg}) as Parameters<typeof {w}>[0])) as {r}"
      else call d arg
    let descs := if conv then s!"const A_{w}: ApiDesc = {apiDesc d.param};\nconst R_{w}: ApiDesc = {apiDesc d.result};\n" else ""
    if cs.isEmpty then
      out := out ++ [s!"{descs}{doc}\nexport const {short}: {r} = {body "null"};"]
    else
      let ps := ", ".intercalate ((ids.zip cs).map fun (x, t) => s!"{x}: {apiTy natT al none t}")
      out := out ++ [s!"{descs}{doc}\nexport function {short}({ps}): {r} \{\n  return {body (nestArgs ids)};\n}"]
    used := used ++ [short]
    fns := fns ++ [(d.id, short)]
    let extra := if conv then s!", arg: A_{w}, res: R_{w}" else ""
    table := table ++ [s!"  {w}: \{ fn: \"{short}\", arity: {cs.length}{extra} }"]
  let anyVariant := exported.any fun d => hasVariant d.param || hasVariant d.result
  let tableSrc := "/** Wire name ↦ positional API function (for tooling and tests). */\nexport const domaincApi: Readonly<Record<string, { readonly fn: string; readonly arity: number" ++
    (if anyVariant then "; readonly arg?: ApiDesc; readonly res?: ApiDesc" else "") ++ " }>> = {\n" ++
    ",\n".intercalate table ++ (if table.isEmpty then "" else "\n") ++ "};"
  -- #165: JSON of every named façade type
  let mut codecs : List String := []
  let mut codecNames : List (String × String × String) := []
  for (t, a) in al do
    let (enc, dec) := (s!"encode{a}", s!"decode{a}")
    if used.contains enc || used.contains dec || bad enc || bad dec then continue
    used := used ++ [enc, dec]
    codecNames := codecNames ++ [(a, enc, dec)]
    codecs := codecs ++ [s!"const J_{a}: JsonDesc = {jsonDesc t};\n/** {a} -> the JSON value format of the fixtures (JSON.stringify gives the text). Not verified. */\nexport function {enc}(v: {a}): unknown \{\n  return jsonEnc(J_{a}, v);\n}\n/** {a} from the JSON value format (from JSON.parse). Not verified. */\nexport function {dec}(j: unknown): Result<{a}, string> \{\n  return jsonDec(J_{a}, j) as Result<{a}, string>;\n}"]
  let jsonPart := if codecs.isEmpty then [] else jsonRuntime :: codecs
  return (aliasDecls natT al ++ (if anyVariant then [apiRuntime tuples] else []) ++ out ++ jsonPart ++ [tableSrc],
    { aliases := al, fns, codecs := codecNames })

def emit (natT : String) (reserved : List String) (bad : String → Bool) (defs : List Def)
    (call : Def → String → String) (tuples : Bool := false) : List String :=
  (emitWithInfo natT reserved bad defs call tuples).1

end DomainC.Backend.TSApi
