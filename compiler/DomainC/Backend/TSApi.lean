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
  | t@(.named _ _ inner) => userTypes inner ++ [t]
  | .prod a b | .sum a b | .result a b => userTypes a ++ userTypes b
  | .option a | .list a => userTypes a
  | _ => []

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
      | .named _ fs inner =>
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

/-- The façade: aliases, then one function (or const) per exported definition.
`call d arg` is the backend's expression calling `d` on the wire argument
`arg`. Definitions whose short name is reserved, not an identifier, or
shared are skipped (their long-name export remains). -/
def emit (natT : String) (reserved : List String) (bad : String → Bool) (defs : List Def)
    (call : Def → String → String) : List String := Id.run do
  let exported := defs.filter (·.export_)
  let al := (aliases reserved (exported.flatMap fun d => userTypes d.param ++ userTypes d.result)).filter (!bad ·.2)
  let shorts := exported.map (lastComp ·.id)
  let mut out : List String := []
  let mut used : List String := reserved ++ al.map (·.2) ++ ["domaincApi"]
  let mut table : List String := []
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
    if cs.isEmpty then
      out := out ++ [s!"{doc}\nexport const {short}: {r} = {call d "null"};"]
    else
      let ps := ", ".intercalate ((ids.zip cs).map fun (x, t) => s!"{x}: {apiTy natT al none t}")
      out := out ++ [s!"{doc}\nexport function {short}({ps}): {r} \{\n  return {call d (nestArgs ids)};\n}"]
    used := used ++ [short]
    table := table ++ [s!"  {mangle d.id}: \{ fn: \"{short}\", arity: {cs.length} }"]
  let tableSrc := "/** Wire name ↦ positional API function (for tooling and tests). */\nexport const domaincApi: Readonly<Record<string, { readonly fn: string; readonly arity: number }>> = {\n" ++
    ",\n".intercalate table ++ (if table.isEmpty then "" else "\n") ++ "};"
  return aliasDecls natT al ++ out ++ [tableSrc]

end DomainC.Backend.TSApi
