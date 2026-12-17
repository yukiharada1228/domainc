import DomainC.IR.Json
import DomainC.Backend.Ident
import DomainC.Verification.Gate
/-!
# Go backend for pure IR logic (#67)

Dependency-free Go (standard library only: `math/big`, `encoding/json`,
`fmt`). Nat/Int are `*big.Int` treated as immutable (every operation
allocates); Nat subtraction saturates. Products/records are `Pair`, sums
`Sum`, options `Option`, results `Result`, lists slices, enums strings.
Not formally verified; checked by the testgen fixtures (Lean reference).
-/
namespace DomainC.Backend.GoIR
open DomainC.IR

def q (s : String) : String := "\"" ++ s ++ "\""

partial def tyGo : Ty → String
  | .bool => "bool"
  | .unit => "struct{}"
  | .nat | .int => "*big.Int"
  | .enum _ _ => "string"
  | .prod a b => s!"Pair[{tyGo a}, {tyGo b}]"
  | .sum a b => s!"Sum[{tyGo a}, {tyGo b}]"
  | .option a => s!"Option[{tyGo a}]"
  | .result e a => s!"Result[{tyGo a}, {tyGo e}]"
  | .named _ _ t => tyGo t
  | .list a => s!"[]{tyGo a}"

structure St where
  fresh : Nat := 0
  lines : Array String := #[]
  indent : Nat := 1
  fns : Array (String × String) := #[]
  owners : Array (String × (String × Ty × Ty × UExpr)) := #[]
  codecs : Array (Ty × Nat) := #[]
  codecSrc : Array String := #[]

abbrev M := StateT St (Except String)

def emitLine (s : String) : M Unit :=
  modify fun st => { st with lines := st.lines.push ("".pushn '\t' st.indent ++ s) }

def freshVar : M String := do
  let st ← get
  set { st with fresh := st.fresh + 1 }
  return s!"v{st.fresh}"

def bindVal (rhs : String) : M String := do
  let x ← freshVar
  emitLine s!"{x} := {rhs}"
  return x

/-- A user binder (let/case/loop) that may be unused: `_ = x` keeps Go happy. -/
def bindUser (rhs : String) : M String := do
  let x ← bindVal rhs
  emitLine s!"_ = {x}"
  return x

def block (k : M String) : M (Array String × String) := do
  let saved := (← get).lines
  modify fun st => { st with lines := #[], indent := st.indent + 1 }
  let r ← k
  let inner := (← get).lines
  modify fun st => { st with lines := saved, indent := st.indent - 1 }
  return (inner, r)

/-- Remove one pair of outer parentheses if they enclose the whole string
(gofmt style for `if` conditions). -/
def stripParens (c : String) : String :=
  if c.startsWith "(" && c.endsWith ")" then
    let inner := (c.drop 1).dropRight 1
    -- balanced inner part: depth never drops below zero
    let ok := (inner.foldl (fun (d, good) ch =>
      if ch == '(' then (d + 1, good) else if ch == ')' then (if d == 0 then (0, false) else (d - 1, good)) else (d, good)) ((0 : Nat), true)).2
    if ok then inner else c
  else c

def branch (resVar head : String) (b₁ b₂ : Array String × String) : M Unit := do
  emitLine s!"{head} \{"
  modify fun st => { st with lines := st.lines ++ b₁.1 }
  emitLine s!"\t{resVar} = {b₁.2}"
  emitLine "} else {"
  modify fun st => { st with lines := st.lines ++ b₂.1 }
  emitLine s!"\t{resVar} = {b₂.2}"
  emitLine "}"

def goName (id : String) : Except String String := do
  let n := id.map fun c => if c == '.' then '_' else c
  unless n.all (fun c => (c.isAlphanum || c == '_') && c.toNat < 128) && n.front.isAlpha do
    throw s!"IR id '{id}' cannot be mapped to a Go identifier"
  return n

def bigLit (i : Int) : String :=
  if -9007199254740991 ≤ i && i ≤ 9007199254740991 then s!"big.NewInt({i})" else s!"mustBig({q (toString i)})"

def binGo {a b c : Ty} : BinOp a b c → String → String → String
  | .natAdd, x, y | .intAdd, x, y => s!"bigAdd({x}, {y})"
  | .natSub, x, y => s!"natSub({x}, {y})"
  | .natDiv, x, y => s!"natDiv({x}, {y})"
  | .natMod, x, y => s!"natMod({x}, {y})"
  | .intSub, x, y => s!"bigSub({x}, {y})"
  | .natMul, x, y | .intMul, x, y => s!"bigMul({x}, {y})"
  | .natEq, x, y | .intEq, x, y => s!"({x}.Cmp({y}) == 0)"
  | .natLt, x, y | .intLt, x, y => s!"({x}.Cmp({y}) < 0)"
  | .natLe, x, y | .intLe, x, y => s!"({x}.Cmp({y}) <= 0)"
  | .and, x, y => s!"({x} && {y})"
  | .or, x, y => s!"({x} || {y})"
  | .boolEq, x, y => s!"({x} == {y})"

def unGo {a b : Ty} : UnOp a b → String → String
  | .not, x => s!"(!{x})"
  | .intNeg, x => s!"bigNeg({x})"
  | .natToInt, x => x

mutual
partial def go {Γ : Ctx} {τ : Ty} (names : List String) : Expr Γ τ → M String
  | .var x => pure ((names[x.toNat]?).getD "nil")
  | .litBool b => pure (if b then "true" else "false")
  | .litNat n => pure (bigLit n)
  | .litInt i => pure (bigLit i)
  | .unit => pure "struct{}{}"
  | @Expr.enumLit _ _ cs i => pure (q ((cs[i.val]?).getD ""))
  | .enumEq a b => do return s!"({← go names a} == {← go names b})"
  | .let_ e b => do
    let x ← bindUser (← go names e)
    go (x :: names) b
  | .ite c t f => do
    let cv ← go names c
    let r ← freshVar
    emitLine s!"var {r} {tyGo τ}"
    let bt ← block (go names t)
    let bf ← block (go names f)
    branch r s!"if {stripParens cv}" bt bf
    return r
  | .bin op a b => do return binGo op (← go names a) (← go names b)
  | .un op a => do return unGo op (← go names a)
  | @Expr.pair _ a b x y => do return s!"Pair[{tyGo a}, {tyGo b}]\{Fst: {← go names x}, Snd: {← go names y}}"
  | .fst p => do return s!"{← go names p}.Fst"
  | .snd p => do return s!"{← go names p}.Snd"
  | @Expr.inl _ a b x => do return s!"Sum[{tyGo a}, {tyGo b}]\{L: {← go names x}}"
  | @Expr.inr _ b a x => do return s!"Sum[{tyGo a}, {tyGo b}]\{Right: true, R: {← go names x}}"
  | .none a => pure s!"Option[{tyGo a}]\{}"
  | @Expr.some _ a x => do return s!"Option[{tyGo a}]\{Some: true, V: {← go names x}}"
  | @Expr.ok _ a e x => do return s!"Result[{tyGo a}, {tyGo e}]\{Ok: true, V: {← go names x}}"
  | @Expr.err _ e a x => do return s!"Result[{tyGo a}, {tyGo e}]\{Err: {← go names x}}"
  | .caseSum s l r => do
    let sv ← bindVal (← go names s)
    let res ← freshVar
    emitLine s!"var {res} {tyGo τ}"
    let bl ← block (do let x ← bindUser s!"{sv}.L"; go (x :: names) l)
    let br ← block (do let x ← bindUser s!"{sv}.R"; go (x :: names) r)
    branch res s!"if !{sv}.Right" bl br
    return res
  | .caseOption o n s => do
    let ov ← bindVal (← go names o)
    let res ← freshVar
    emitLine s!"var {res} {tyGo τ}"
    let bs ← block (do let x ← bindUser s!"{ov}.V"; go (x :: names) s)
    let bn ← block (go names n)
    branch res s!"if {ov}.Some" bs bn
    return res
  | .caseResult r be ba => do
    let rv ← bindVal (← go names r)
    let res ← freshVar
    emitLine s!"var {res} {tyGo τ}"
    let bo ← block (do let x ← bindUser s!"{rv}.V"; go (x :: names) ba)
    let bErr ← block (do let x ← bindUser s!"{rv}.Err"; go (x :: names) be)
    branch res s!"if {rv}.Ok" bo bErr
    return res
  | .nil a => pure s!"[]{tyGo a}\{}"
  | @Expr.cons _ a x xs => do
    let xv ← go names x
    let xsv ← go names xs
    return s!"append([]{tyGo a}\{{xv}}, {xsv}...)"
  | @Expr.foldl _ _ b step init xs => do
    let xsv ← bindVal (← go names xs)
    let acc ← freshVar
    emitLine s!"var {acc} {tyGo b} = {← go names init}"
    let x ← freshVar
    emitLine s!"for _, {x} := range {xsv} \{"
    let (body, r) ← block (do emitLine s!"_ = {x}"; go (x :: acc :: names) step)
    modify fun st => { st with lines := st.lines ++ body }
    emitLine s!"\t{acc} = {r}"
    emitLine "}"
    return acc
  | .wrap x => go names x
  | .unwrap x => go names x
  | @Expr.call _ σ ρ name body arg => do
    let fn ← StateT.lift (goName name)
    let av ← go names arg
    let key := (name, σ, ρ, body.erase)
    match (← get).owners.find? (·.1 == fn) with
    | some (_, k) => unless k == key do throw s!"name collision for Go function '{fn}'"
    | none =>
      modify fun st => { st with owners := st.owners.push (fn, key) }
      let src ← fnSource fn σ ρ body
      modify fun st => { st with fns := st.fns.push (fn, src) }
    return s!"{fn}({av})"

partial def fnSource (fn : String) (σ ρ : Ty) (body : Expr [σ] ρ) : M String := do
  let st ← get
  set { st with lines := #[], indent := 1, fresh := 0 }
  let r ← go ["arg"] body
  let ls := (← get).lines
  modify fun s => { s with lines := st.lines, indent := st.indent, fresh := st.fresh }
  return "\n".intercalate ([s!"func {fn}(arg {tyGo σ}) {tyGo ρ} \{", "\t_ = arg"] ++ ls.toList ++ [s!"\treturn {r}", "}"])
end

/-! ## JSON codecs (value format of `DomainC.IR.Value`) -/

partial def codecIdx (τ : Ty) : M Nat := do
  if let some (_, i) := (← get).codecs.find? (·.1 == τ) then return i
  let i := (← get).codecs.size
  modify fun st => { st with codecs := st.codecs.push (τ, i) }
  let T := tyGo τ
  -- #82: a variant is its nested sum
  let inner? : Option Ty := match τ with
    | .named _ _ t => if τ.isVariant then some t else none
    | _ => none
  let (dec, enc) ← if let some t := inner? then (do
      let k ← codecIdx t
      pure (s!"return dec{k}(j)", s!"return enc{k}(v)")) else match τ with
    | .bool => pure ("b, ok := j.(bool)\n\tif !ok {\n\t\treturn false, fmt.Errorf(\"expected boolean\")\n\t}\n\treturn b, nil", "return v")
    | .unit => pure ("if j != nil {\n\t\treturn struct{}{}, fmt.Errorf(\"expected null\")\n\t}\n\treturn struct{}{}, nil", "return nil")
    | .nat => pure ("return decodeBig(j, \"$nat\", false)", "return map[string]any{\"$nat\": v.String()}")
    | .int => pure ("return decodeBig(j, \"$int\", true)", "return map[string]any{\"$int\": v.String()}")
    | .enum _ cs => pure (s!"s, ok := j.(string)\n\tif !ok \{\n\t\treturn \"\", fmt.Errorf(\"expected enum string\")\n\t}\n\tswitch s \{\n\tcase {", ".intercalate (cs.map q)}:\n\t\treturn s, nil\n\t}\n\treturn \"\", fmt.Errorf(\"bad enum value\")", "return v")
    | .prod a b => do
      let ia ← codecIdx a
      let ib ← codecIdx b
      pure (s!"var z {T}\n\tarr, ok := j.([]any)\n\tif !ok || len(arr) != 2 \{\n\t\treturn z, fmt.Errorf(\"expected pair\")\n\t}\n\tx, err := dec{ia}(arr[0])\n\tif err != nil \{\n\t\treturn z, err\n\t}\n\ty, err := dec{ib}(arr[1])\n\tif err != nil \{\n\t\treturn z, err\n\t}\n\treturn {T}\{Fst: x, Snd: y}, nil",
            s!"return []any\{enc{ia}(v.Fst), enc{ib}(v.Snd)}")
    | .sum a b => do
      let ia ← codecIdx a
      let ib ← codecIdx b
      pure (s!"var z {T}\n\tm, tag, ok := tagged(j, \"value\")\n\tif !ok \{\n\t\treturn z, fmt.Errorf(\"bad sum\")\n\t}\n\tswitch tag \{\n\tcase \"Inl\":\n\t\tx, err := dec{ia}(m[\"value\"])\n\t\treturn {T}\{L: x}, err\n\tcase \"Inr\":\n\t\tx, err := dec{ib}(m[\"value\"])\n\t\treturn {T}\{Right: true, R: x}, err\n\t}\n\treturn z, fmt.Errorf(\"bad sum\")",
            s!"if v.Right \{\n\t\treturn map[string]any\{\"_tag\": \"Inr\", \"value\": enc{ib}(v.R)}\n\t}\n\treturn map[string]any\{\"_tag\": \"Inl\", \"value\": enc{ia}(v.L)}")
    | .option a => do
      let ia ← codecIdx a
      pure (s!"var z {T}\n\tif m, ok := j.(map[string]any); ok && len(m) == 1 && m[\"_tag\"] == \"None\" \{\n\t\treturn z, nil\n\t}\n\tm, tag, ok := tagged(j, \"value\")\n\tif !ok || tag != \"Some\" \{\n\t\treturn z, fmt.Errorf(\"bad option\")\n\t}\n\tx, err := dec{ia}(m[\"value\"])\n\treturn {T}\{Some: true, V: x}, err",
            s!"if !v.Some \{\n\t\treturn map[string]any\{\"_tag\": \"None\"}\n\t}\n\treturn map[string]any\{\"_tag\": \"Some\", \"value\": enc{ia}(v.V)}")
    | .result e a => do
      let ie ← codecIdx e
      let ia ← codecIdx a
      pure (s!"var z {T}\n\tif m, tag, ok := tagged(j, \"value\"); ok && tag == \"Ok\" \{\n\t\tx, err := dec{ia}(m[\"value\"])\n\t\treturn {T}\{Ok: true, V: x}, err\n\t}\n\tif m, tag, ok := tagged(j, \"error\"); ok && tag == \"Error\" \{\n\t\tx, err := dec{ie}(m[\"error\"])\n\t\treturn {T}\{Err: x}, err\n\t}\n\treturn z, fmt.Errorf(\"bad result\")",
            s!"if v.Ok \{\n\t\treturn map[string]any\{\"_tag\": \"Ok\", \"value\": enc{ia}(v.V)}\n\t}\n\treturn map[string]any\{\"_tag\": \"Error\", \"error\": enc{ie}(v.Err)}")
    | .named _ fs t => do
      let some cs := t.components fs.length | throw "record shape"
      let idxs ← cs.mapM codecIdx
      let n := fs.length
      -- nested pair accessor for component i
      let path (i : Nat) : String :=
        if n == 1 then "" else
        (String.join ((List.range (min i (n - 1))).map fun _ => ".Snd")) ++ (if i < n - 1 then ".Fst" else "")
      let decs := ((List.range n).zip (fs.zip idxs)).map fun (i, (f, k)) =>
        s!"\tf{i}, err := dec{k}(m[{q f}])\n\tif err != nil \{\n\t\treturn z, err\n\t}"
      let rec build (i : Nat) (rest : List Ty) : String := match rest with
        | [] => "struct{}{}"
        | [_] => s!"f{i}"
        | c :: cs' => s!"Pair[{tyGo c}, {tyGo (cs'.foldr (fun t acc => if acc == .unit then t else .prod t acc) .unit)}]\{Fst: f{i}, Snd: {build (i+1) cs'}}"
      let keys := ", ".intercalate (fs.map q)
      let encs := ", ".intercalate (((List.range n).zip (fs.zip idxs)).map fun (i, (f, k)) => s!"{q f}: enc{k}(v{path i})")
      -- a record without fields reads no members (#82)
      let mv := if n == 0 then "_" else "m"
      pure (s!"var z {T}\n\t{mv}, ok := exactObj(j, []string\{{keys}})\n\tif !ok \{\n\t\treturn z, fmt.Errorf(\"bad record\")\n\t}\n" ++ "\n".intercalate decs ++ s!"\n\treturn {build 0 cs}, nil",
            s!"return map[string]any\{{encs}}")
    | .list a => do
      let ia ← codecIdx a
      pure (s!"arr, ok := j.([]any)\n\tif !ok \{\n\t\treturn nil, fmt.Errorf(\"expected array\")\n\t}\n\tout := {T}\{}\n\tfor _, x := range arr \{\n\t\td, err := dec{ia}(x)\n\t\tif err != nil \{\n\t\t\treturn nil, err\n\t\t}\n\t\tout = append(out, d)\n\t}\n\treturn out, nil",
            s!"out := []any\{}\n\tfor _, x := range v \{\n\t\tout = append(out, enc{ia}(x))\n\t}\n\treturn out")
  let src := s!"func dec{i}(j any) ({T}, error) \{\n\t{dec}\n}\n\nfunc enc{i}(v {T}) any \{\n\t{enc}\n}"
  modify fun st => { st with codecSrc := st.codecSrc.push src }
  return i

def prelude : String := (include_str "go_prelude.go.txt").trimRight

def emitModule (v : DomainC.Verification.VerifiedIR) (pkg : String) : Except String String := do
  let act : M (List String) := do
    let mut entries := []
    for d in v.defs.filter (·.export_) do
      let fn ← StateT.lift (goName d.id)
      let key := (d.id, d.param, d.result, d.body.erase)
      if let some (_, k) := (← get).owners.find? (·.1 == fn) then
        unless k == key do throw s!"name collision for '{d.id}'"
      modify fun st => { st with owners := (st.owners.filter (·.1 != fn)).push (fn, key) }
      let src ← fnSource fn d.param d.result d.body
      modify fun st => { st with fns := (st.fns.filter (·.1 != fn)).push (fn, src) }
      let ip ← codecIdx d.param
      let ir ← codecIdx d.result
      entries := entries ++ [s!"\t{q fn}: func(j any) (any, error) \{\n\t\ta, err := dec{ip}(j)\n\t\tif err != nil \{\n\t\t\treturn nil, err\n\t\t}\n\t\treturn enc{ir}({fn}(a)), nil\n\t},"]
    return entries
  let (entries, st) ← act.run {}
  let header := s!"// Code generated by domainc from IR module {v.entry}. DO NOT EDIT.\n// Not formally verified (backend/emission not_verified); checked by fixtures.\n\npackage {pkg}"
  let table := "// Entries decodes a JSON argument (domainc value format), runs the\n// function and encodes the result. Malformed or negative-Nat input is an error.\nvar Entries = map[string]func(any) (any, error){\n" ++ "\n".intercalate entries ++ "\n}"
  return "\n\n".intercalate ([header, prelude] ++ st.fns.toList.map (·.2) ++ st.codecSrc.toList ++ [table]) ++ "\n"

end DomainC.Backend.GoIR
