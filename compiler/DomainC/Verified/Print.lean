import DomainC.Verified.Compile
import DomainC.IR.Json
import DomainC.Verification.Gate
import DomainC.Backend.TSApi
/-!
# Printing verified `JExpr` as TypeScript (D16; emission NOT verified)

The printer renders the proved-correct `JExpr` (from `compile`) as
TypeScript expressions: bindings and case analyses become immediately
invoked typed arrow functions, so the output is pure and strict-typed via
the printing annotations. The printer itself is not verified
(`emission = not_verified`); differential tests compare it with the Lean
evaluator.
-/
namespace DomainC.Verified
open DomainC.IR

structure PSt where
  fns : Array (String × String) := #[]
  owners : Array (String × String × String) := #[]  -- (ts name, param, result) per IR name

abbrev PM := StateT PSt (Except String)

def q (s : String) : String := "\"" ++ s ++ "\""

def fnName (id : String) : Except String String := do
  let n := "f_" ++ id.map fun c => if c == '.' then '_' else c
  unless n.all fun c => (c.isAlphanum || c == '_') && c.toNat < 128 do
    throw s!"IR id '{id}' cannot be mapped to a TypeScript identifier"
  return n

def op2 (o : JOp2) (a b : String) : String :=
  match o with
  | .add => s!"({a} + {b})" | .sub => s!"({a} - {b})" | .mul => s!"({a} * {b})"
  | .natSub => s!"natSub({a}, {b})"
  | .natDiv => s!"natDiv({a}, {b})"
  | .natMod => s!"natMod({a}, {b})"
  | .lt => s!"({a} < {b})" | .le => s!"({a} <= {b})" | .eqv => s!"({a} === {b})"
  | .and => s!"({a} && {b})" | .or => s!"({a} || {b})"

/-- Elements of a `cons` spine and its tail (`none` when it ends in `nil`). -/
def consSpine : JExpr → List JExpr × Option JExpr
  | .cons x xs => let (es, t) := consSpine xs; (x :: es, t)
  | .nil => ([], none)
  | e => ([], some e)

mutual
partial def pr (names : List String) (depth : Nat) : JExpr → PM String
  | .var i => pure ((names[i]?).getD "undefined")
  | .bool b => pure (if b then "true" else "false")
  | .big i => pure (if i < 0 then s!"(-{i.natAbs}n)" else s!"{i.natAbs}n")
  | .null => pure "null"
  | .str s => pure (q s)
  | .pair a b => do return s!"[{← pr names depth a}, {← pr names depth b}]"
  | .idx e i => do return s!"{← pr names depth e}[{i}]"
  | .tagged t f e => do return s!"\{ _tag: {q t}, {f}: {← pr names depth e} }"
  | .tag0 t => pure s!"\{ _tag: {q t} }"
  | .op2 o a b => do return op2 o (← pr names depth a) (← pr names depth b)
  | .op1 .not a => do return s!"(!{← pr names depth a})"
  | .op1 .neg a => do return s!"(-{← pr names depth a})"
  | .op1 .toInt a => pr names depth a
  | .cond c t f => do return s!"({← pr names depth c} ? {← pr names depth t} : {← pr names depth f})"
  | .letE ty resTy e b => do
    let v := s!"_v{depth}"
    return s!"((({v}: {ty}): {resTy} => ({← pr (v :: names) (depth + 1) b}))({← pr names depth e}))"
  | .caseTag s tA fA a fB b tyS tyA tyB tyRes => do
    let sv := s!"s{depth}"
    let v := s!"_v{depth}"
    let branch (f : Option String) (ty : String) (body : JExpr) : PM String := match f with
      | none => pr names (depth + 1) body
      | some fld => do
        return s!"((({v}: {ty}): {tyRes} => ({← pr (v :: names) (depth + 1) body}))({sv}.{fld}))"
    return s!"((({sv}: {tyS}): {tyRes} => ({sv}._tag === {q tA} ? {← branch fA tyA a} : {← branch fB tyB b}))({← pr names depth s}))"
  | .nil => pure "[]"
  | .cons x xs => do
    -- #97: print a literal spine flat (`[a, b]`): an array literal inside a
    -- spread loses its contextual tuple type in TypeScript. Spread only a
    -- non-literal tail.
    let (es, tail) := consSpine (.cons x xs)
    let elems ← es.mapM (pr names depth)
    match tail with
    | none => return s!"[{", ".intercalate elems}]"
    | some t => return s!"[{", ".intercalate elems}, ...{← pr names depth t}]"
  | .foldl tyA tyB step init xs => do
    let vx := s!"_x{depth}"
    let va := s!"_a{depth}"
    let body ← pr (vx :: va :: names) (depth + 1) step
    return s!"({← pr names depth xs}).reduce<{tyB}>((({va}: {tyB}, {vx}: {tyA}): {tyB} => ({body})), {← pr names depth init})"
  | .call name pTy rTy body arg => do
    let fn ← StateT.lift (fnName name)
    match (← get).owners.find? (·.1 == fn) with
    | some (_, p, r) =>
      unless p == pTy && r == rTy do throw s!"name collision for function '{name}'"
    | none =>
      modify fun st => { st with owners := st.owners.push (fn, pTy, rTy) }
      let src ← fnSrc false fn pTy rTy body
      modify fun st => { st with fns := st.fns.push (fn, src) }
    return s!"{fn}({← pr names depth arg})"

partial def fnSrc (exported : Bool) (fn pTy rTy : String) (body : JExpr) : PM String := do
  let b ← pr ["_p"] 0 body
  return s!"{if exported then "export " else ""}function {fn}(_p: {pTy}): {rTy} \{\n  return {b};\n}"
end

/-- Runtime type descriptor of the verified representation (for codecs). -/
partial def desc : Ty → String
  | .bool => "{ k: \"bool\" }"
  | .unit => "{ k: \"unit\" }"
  | .nat => "{ k: \"nat\" }"
  | .int => "{ k: \"int\" }"
  | .enum _ cs => "{ k: \"enum\", cs: [" ++ ", ".intercalate (cs.map q) ++ "] }"
  | .prod a b => s!"\{ k: \"prod\", a: {desc a}, b: {desc b} }"
  | .sum a b => s!"\{ k: \"sum\", a: {desc a}, b: {desc b} }"
  | .option a => s!"\{ k: \"option\", a: {desc a} }"
  | .result e a => s!"\{ k: \"result\", e: {desc e}, a: {desc a} }"
  | ty@(.named _ fs t) =>
    if ty.isVariant then desc t  -- #82: a variant is its nested sum
    else "{ k: \"record\", fs: [" ++ ", ".intercalate (fs.map q) ++ s!"], t: {desc t} }"
  | .list a => s!"\{ k: \"list\", a: {desc a} }"

def prelude : String := include_str "prelude.ts"

/-- Emit a verified-backend module. Every definition must satisfy `enumsWf`
(precondition of `compile_correct`); otherwise emission is refused. -/
def emitModuleWithInfo (v : DomainC.Verification.VerifiedIR) : Except String (String × Backend.TSApi.Info) := do
  let moduleName := v.entry
  let defs := v.defs
  for d in defs do
    unless enumsWf d.body do throw s!"{d.id}: enum comparison on a type with duplicate constructors"
  let act : PM (List String) := do
    let mut entries := []
    for d in defs.filter (·.export_) do
      let fn ← StateT.lift (fnName d.id)
      let tsn := d.id.map fun c => if c == '.' then '_' else c
      let pT := tsTy d.param
      let rT := tsTy d.result
      if let some (_, p, r) := (← get).owners.find? (·.1 == fn) then
        unless p == pT && r == rT do throw s!"name collision for '{d.id}'"
      modify fun st => { st with owners := (st.owners.filter (·.1 != fn)).push (fn, pT, rT) }
      let src ← fnSrc true fn pT rT (compile d.body)
      modify fun st => { st with fns := (st.fns.filter (·.1 != fn)).push (fn, src) }
      entries := entries ++ [s!"export const {tsn} = {fn};\nconst D_{tsn}_arg: Desc = {desc d.param};\nconst D_{tsn}_res: Desc = {desc d.result};\nexport function decode_{tsn}_arg(j: unknown): Result<{pT}, string> \{\n  return decodeV(D_{tsn}_arg, j) as Result<{pT}, string>;\n}\nexport function encode_{tsn}_result(v: {rT}): unknown \{\n  return encodeV(D_{tsn}_res, v);\n}"]
    return entries
  let (entries, st) ← act.run {}
  let header := s!"// Generated by domainc (verified backend) from IR module {moduleName}. Do not edit.\n// backend=verified: DomainC.Verified.compile_correct (Lean kernel) proves the JExpr\n// AST denotes the IR semantics. emission (this text) and the JS engine are NOT verified."
  -- #84: positional API with object records over the tuple representation
  let reserved := ["natSub", "natDiv", "natMod", "Desc", "DECIMAL", "own", "exact", "get", "ok", "err",
    "splitN", "joinN", "components", "decodeV", "encodeV", "toRep", "fromRep", "Result", "Nat"] ++
    ((defs.filter (·.export_)).map fun (d : Def) => d.id.map fun c => if c == '.' then '_' else c)
  let callV := fun (d : Def) (arg : String) =>
    let tsn := d.id.map fun c => if c == '.' then '_' else c
    s!"fromRep(D_{tsn}_res, {tsn}(toRep(D_{tsn}_arg, {arg}) as {tsTy d.param})) as {Backend.TSApi.apiTy "Nat" [] none d.result}"
  -- #115: the façade types naturals like the default backend (a branded
  -- bigint; values are non-negative by construction), so application code
  -- can be written once for both backends. Type-level only.
  let natDecl := "/** A natural number (non-negative bigint), as in the default backend. */\nexport type Nat = bigint & { readonly __brand: \"Nat\" };"
  let (api, info) := Backend.TSApi.emitWithInfo "Nat" reserved (fun n => n.startsWith "f_" || n.startsWith "D_" ||
      n.startsWith "decode_" || n.startsWith "encode_") defs callV (tuples := true)
  return ("\n\n".intercalate ([header, prelude] ++ st.fns.toList.map (·.2) ++ entries ++ natDecl :: api) ++ "\n", info)

def emitModule (v : DomainC.Verification.VerifiedIR) : Except String String :=
  (·.1) <$> emitModuleWithInfo v

end DomainC.Verified
