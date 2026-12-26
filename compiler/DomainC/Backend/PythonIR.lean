import DomainC.IR.Json
import DomainC.Verification.Gate
import DomainC.Backend.TSApi
/-!
# Python backend for pure IR logic (ADR-0046)

Dependency-free Python (standard library only: `dataclasses`, `enum`, `re`,
`typing`). Nat/Int are `int` (arbitrary precision); Nat subtraction
saturates. Inside the module, products and records are 2-tuples, sums
`(0, x) | (1, x)`, options `None | (x,)`, results `(True, v) | (False, e)`,
lists tuples and enums strings. Function bodies are statements (no deep
expression nesting): `if` chains become `elif`, folds become `for` loops.

On top, a façade for application code (like ADR-0032 / ADR-0040): frozen
dataclasses for records and variant constructors, `Enum` classes, and one
snake_case function per exported definition taking the Lean parameters
positionally. The JSON codec and the façade conversion are driven by type
descriptors (see `py_prelude.py`).

Not formally verified; checked by the testgen fixtures (Lean reference).
-/
namespace DomainC.Backend.PythonIR
open DomainC.IR

def q (s : String) : String := "\"" ++ s ++ "\""

def pyTuple : List String → String
  | [] => "()"
  | [x] => s!"({x},)"
  | xs => "(" ++ ", ".intercalate xs ++ ")"

def pyKeywords : List String :=
  ["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def",
   "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda",
   "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield", "match", "case", "type"]

/-- Module-level names the generated module itself relies on. -/
def pyUsed : List String :=
  ["int", "str", "bool", "dict", "list", "tuple", "range", "reversed", "zip", "getattr", "len", "ValueError",
   "TypeError", "dataclass", "Enum", "Any", "Callable", "Dict", "Generic", "Optional", "Sequence", "Tuple",
   "TypeVar", "Union", "Ok", "Err", "Result", "Some", "Option", "Inl", "Inr", "Sum", "ENTRIES", "API", "arg",
   "annotations"]

/-- `v12`: the shape of the local variables of generated functions. -/
def isLocalName (n : String) : Bool :=
  n.startsWith "v" && n.length > 1 && (n.drop 1).all Char.isDigit

/-- An identifier that generated Python may define at module level (never
starts with `_`: that prefix is the module's private namespace). -/
def isPyIdent (n : String) : Bool :=
  (match n.toList with
   | c :: cs => c.isAlpha && c.toNat < 128 && cs.all fun d => (d.isAlphanum || d == '_') && d.toNat < 128
   | [] => false) && !pyKeywords.contains n && !pyUsed.contains n && !isLocalName n

/-- camelCase / PascalCase → snake_case (`graceUntil` ↦ `grace_until`). -/
def snake (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : List Char := []
  for i in [0:cs.size] do
    let c := cs[i]!
    if c.isUpper then
      let brk := match (if i > 0 then cs[i - 1]? else none) with
        | some p => p.isLower || p.isDigit || (p.isUpper && ((cs[i + 1]?).map Char.isLower).getD false)
        | none => false
      if brk then out := '_' :: out
      out := c.toLower :: out
    else out := c :: out
  return String.mk out.reverse

def upperSnake (s : String) : String := (snake s).map Char.toUpper

def capFirst (s : String) : String :=
  match s.toList with
  | c :: cs => String.mk (c.toUpper :: cs)
  | [] => s

structure St where
  fresh : Nat := 0
  lines : Array String := #[]
  indent : Nat := 1
  fns : Array (String × String) := #[]
  owners : Array (String × (String × Ty × Ty × UExpr)) := #[]

abbrev M := StateT St (Except String)

def ind (n : Nat) : String := "".pushn ' ' (4 * n)

def emitLine (s : String) : M Unit :=
  modify fun st => { st with lines := st.lines.push (ind st.indent ++ s) }

def freshVar : M String := do
  let st ← get
  set { st with fresh := st.fresh + 1 }
  return s!"v{st.fresh}"

/-- The variable a conditional assigns its value to: the destination when
there is one, else a fresh variable (declared, so that a type checker does
not fix its type from the first branch). -/
def resultVar (dest : Option String) : M String := do
  match dest with
  | some d => pure d
  | none =>
    let r ← freshVar
    emitLine s!"{r}: Any"
    return r

def bindVal (rhs : String) : M String := do
  let x ← freshVar
  emitLine s!"{x} = {rhs}"
  return x

/-- A variable or a subscript path of one (`v3[1][0]`): cheap to repeat. -/
def isPath (e : String) : Bool :=
  !e.isEmpty && e.all fun c => c.isAlphanum || c == '_' || c == '[' || c == ']'

/-- An expression that will be used several times: bound unless it is a path. -/
def atom (e : String) : M String := if isPath e then pure e else bindVal e

/-- The lines of a nested block whose last action assigns its value to `r`. -/
def branchBlock (r : String) (k : M String) : M (Array String) := do
  let saved := (← get).lines
  modify fun st => { st with lines := #[], indent := st.indent + 1 }
  let v ← k
  unless v == r do emitLine s!"{r} = {v}"
  if (← get).lines.isEmpty then emitLine "pass"
  let inner := (← get).lines
  modify fun st => { st with lines := saved, indent := st.indent - 1 }
  return inner

/-- Remove one pair of outer parentheses if they enclose the whole string. -/
def stripParens (c : String) : String :=
  if c.startsWith "(" && c.endsWith ")" then
    let inner := (c.drop 1).dropRight 1
    let ok := (inner.foldl (fun (d, good) ch =>
      if ch == '(' then (d + 1, good) else if ch == ')' then (if d == 0 then (0, false) else (d - 1, good)) else (d, good)) ((0 : Nat), true)).2
    if ok then inner else c
  else c

/-- `if cond: bt else: bf`. An else block that is exactly one `if` statement
is flattened to `elif`, so chains (one test per command or constructor) do
not nest: Python limits the indentation depth. -/
def emitIf (cond : String) (bt bf : Array String) : M Unit := do
  emitLine s!"if {cond}:"
  let cur := ind (← get).indent
  let pad := cur ++ ind 1
  let tops := bf.toList.filterMap fun l =>
    if l.startsWith pad && !(l.drop pad.length).startsWith " " then some (l.drop pad.length) else none
  let sole := match tops with
    | first :: rest => first.startsWith "if " && rest.all fun l => l.startsWith "elif " || l == "else:"
    | [] => false
  if sole then
    let ded := bf.map (·.drop 4)
    let first := cur ++ "el" ++ (ded[0]!.drop cur.length)
    modify fun st => { st with lines := st.lines ++ bt ++ #[first] ++ ded.extract 1 ded.size }
  else
    modify fun st => { st with lines := st.lines ++ bt }
    emitLine "else:"
    modify fun st => { st with lines := st.lines ++ bf }

def pyName (id : String) : Except String String := do
  let n := id.map fun c => if c == '.' then '_' else c
  unless isPyIdent n do
    throw s!"IR id '{id}' cannot be mapped to a Python identifier"
  return n

def binPy {a b c : Ty} : BinOp a b c → String → String → String
  | .natAdd, x, y | .intAdd, x, y => s!"({x} + {y})"
  | .natSub, x, y => s!"_nat_sub({x}, {y})"
  | .natDiv, x, y => s!"_nat_div({x}, {y})"
  | .natMod, x, y => s!"_nat_mod({x}, {y})"
  | .intSub, x, y => s!"({x} - {y})"
  | .natMul, x, y | .intMul, x, y => s!"({x} * {y})"
  | .natEq, x, y | .intEq, x, y | .boolEq, x, y => s!"({x} == {y})"
  | .natLt, x, y | .intLt, x, y => s!"({x} < {y})"
  | .natLe, x, y | .intLe, x, y => s!"({x} <= {y})"
  | .and, x, y => s!"({x} and {y})"
  | .or, x, y => s!"({x} or {y})"

def unPy {a b : Ty} : UnOp a b → String → String
  | .not, x => s!"(not {x})"
  | .intNeg, x => s!"(-{x})"
  | .natToInt, x => x

mutual
/-- Compile an expression: emits statements and returns a Python expression.
`dest` (tail position only) is a variable the value will be assigned to; a
conditional then assigns to it directly instead of to a fresh variable. -/
partial def go {Γ : Ctx} {τ : Ty} (names : List String) (dest : Option String) : Expr Γ τ → M String
  | .var x => pure ((names[x.toNat]?).getD "None")
  | .litBool b => pure (if b then "True" else "False")
  | .litNat n => pure (toString n)
  | .litInt i => pure (if i < 0 then s!"({i})" else toString i)
  | .unit => pure "None"
  | @Expr.enumLit _ _ cs i => pure (q ((cs[i.val]?).getD ""))
  | .enumEq a b => do
    let x ← go names none a
    let y ← go names none b
    return s!"({x} == {y})"
  | .let_ e b => do
    let x ← atom (← go names none e)
    go (x :: names) dest b
  | .ite c t f => do
    let cv ← go names none c
    let r ← resultVar dest
    let bt ← branchBlock r (go names (some r) t)
    let bf ← branchBlock r (go names (some r) f)
    emitIf (stripParens cv) bt bf
    return r
  | .bin op a b => do
    let x ← go names none a
    let y ← go names none b
    return binPy op x y
  | .un op a => do return unPy op (← go names none a)
  | .pair x y => do
    let a ← go names none x
    let b ← go names none y
    return s!"({a}, {b})"
  | .fst p => do return s!"{← go names none p}[0]"
  | .snd p => do return s!"{← go names none p}[1]"
  | .inl _ x => do return s!"(0, {← go names none x})"
  | .inr _ x => do return s!"(1, {← go names none x})"
  | .none _ => pure "None"
  | .some x => do return s!"({← go names none x},)"
  | .ok _ x => do return s!"(True, {← go names none x})"
  | .err _ x => do return s!"(False, {← go names none x})"
  | .caseSum s l r => do
    let sv ← atom (← go names none s)
    let res ← resultVar dest
    let bl ← branchBlock res (go (s!"{sv}[1]" :: names) (some res) l)
    let br ← branchBlock res (go (s!"{sv}[1]" :: names) (some res) r)
    emitIf s!"{sv}[0] == 0" bl br
    return res
  | .caseOption o n s => do
    let ov ← atom (← go names none o)
    let res ← resultVar dest
    let bs ← branchBlock res (go (s!"{ov}[0]" :: names) (some res) s)
    let bn ← branchBlock res (go names (some res) n)
    emitIf s!"{ov} is not None" bs bn
    return res
  | .caseResult r be ba => do
    let rv ← atom (← go names none r)
    let res ← resultVar dest
    let bo ← branchBlock res (go (s!"{rv}[1]" :: names) (some res) ba)
    let bErr ← branchBlock res (go (s!"{rv}[1]" :: names) (some res) be)
    emitIf s!"{rv}[0]" bo bErr
    return res
  | .nil _ => pure "()"
  | .cons x xs => do
    let xv ← go names none x
    let xsv ← go names none xs
    return s!"(({xv},) + {xsv})"
  | .foldl step init xs => do
    let xsv ← go names none xs
    let iv ← go names none init
    let acc ← freshVar
    emitLine s!"{acc}: Any = {iv}"
    let x ← freshVar
    emitLine s!"for {x} in {xsv}:"
    let body ← branchBlock acc (go (x :: acc :: names) (some acc) step)
    modify fun st => { st with lines := st.lines ++ body }
    return acc
  | .wrap x => go names dest x
  | .unwrap x => go names dest x
  | @Expr.call _ σ ρ name body arg => do
    let fn ← StateT.lift (pyName name)
    let av ← go names none arg
    let key := (name, σ, ρ, body.erase)
    match (← get).owners.find? (·.1 == fn) with
    | some (_, k) => unless k == key do throw s!"name collision for Python function '{fn}'"
    | none =>
      modify fun st => { st with owners := st.owners.push (fn, key) }
      let src ← fnSource fn σ ρ body
      modify fun st => { st with fns := st.fns.push (fn, src) }
    return s!"{fn}({av})"

partial def fnSource (fn : String) (σ ρ : Ty) (body : Expr [σ] ρ) : M String := do
  let st ← get
  set { st with lines := #[], indent := 1, fresh := 0 }
  let r ← go ["arg"] none body
  let ls := (← get).lines
  modify fun s => { s with lines := st.lines, indent := st.indent, fresh := st.fresh }
  return "\n".intercalate ([s!"def {fn}(arg: Any) -> Any:"] ++ ls.toList ++ [s!"    return {r}"])
end

/-! ## Façade (named types, positional functions) -/

/-- A variant's constructors: (constructor, field names, field types); `none`
when a constructor's payload is not a record. -/
def ctorsOf (t : Ty) : Option (List (String × List String × List Ty)) :=
  match t with
  | .named _ cs inner =>
    ((inner.alternatives cs.length).getD []).zip cs |>.mapM fun (l, c) => match l with
      | .named _ fs li => (li.components fs.length).map fun ts => (c, fs, ts)
      | _ => none
  | _ => none

/-- Field names usable as dataclass attributes (snake_case, distinct). -/
def attrsOk (fs : List String) : Bool :=
  let as := fs.map snake
  fs.all TSApi.isIdent && as.all (fun a => isPyIdent a || pyUsed.contains a) && as.eraseDups.length == as.length

/-- Python class name for each user type that can have one. Types whose name
is shared, reserved or not an identifier get none (functions using them get
no façade; their long-name function remains). -/
def apiAliases (reserved : List String) (tys : List Ty) : List (Ty × String) := Id.run do
  let found := tys.eraseDups
  let mut out : List (Ty × String) := []
  let mut taken := reserved
  for t in found do
    let some n := TSApi.tyName t | continue
    if (found.filter fun u => TSApi.tyName u == some n).length != 1 then continue
    let shapeOk : Bool := match t with
      | .named _ fs inner =>
        if t.isVariant then
          match ctorsOf t with
          | some cs => cs.all (fun (c, cfs, _) => TSApi.isIdent c && attrsOk cfs) &&
              (cs.map fun (c, _, _) => capFirst c).eraseDups.length == cs.length
          | none => false
        else attrsOk fs && (inner.components fs.length).isSome
      | .enum _ cs => cs.all TSApi.isIdent && (cs.map upperSnake).eraseDups.length == cs.length
      | _ => true
    if !shapeOk then continue
    let extra (a : String) : List String :=
      if t.isVariant then ((ctorsOf t).getD []).map fun (c, _, _) => a ++ capFirst c else []
    let cands := [capFirst (TSApi.lastComp n), capFirst (TSApi.mangle n)]
    match cands.find? fun a => isPyIdent a && !taken.contains a && (extra a).all fun x => isPyIdent x && !taken.contains x with
    | some a =>
      out := out ++ [(t, a)]
      taken := taken ++ [a] ++ extra a
    | none => pure ()
  return out

/-- The façade type hint (none if a user type has no class). `p` qualifies
the module's own names (`domain.` when printed for another module). -/
partial def apiPy (al : List (Ty × String)) (p : String := "") : Ty → Option String
  | .bool => some "bool"
  | .unit => some "None"
  | .nat | .int => some "int"
  | t@(.enum _ _) => (al.find? (·.1 == t)).map (p ++ ·.2)
  | .prod a b => do return s!"tuple[{← apiPy al p a}, {← apiPy al p b}]"
  | .sum a b => do return s!"{p}Sum[{← apiPy al p a}, {← apiPy al p b}]"
  | .option a => do return s!"{p}Option[{← apiPy al p a}]"
  | .result e a => do return s!"{p}Result[{← apiPy al p a}, {← apiPy al p e}]"
  | .list a => do return s!"Sequence[{← apiPy al p a}]"
  | t@(.named _ _ _) => (al.find? (·.1 == t)).map (p ++ ·.2)

/-- Descriptor expression of a type; aliased types refer to their `_D_`
constant unless `expand` (the constant's own definition). -/
partial def desc (al : List (Ty × String)) (t : Ty) (expand : Bool := false) : String :=
  match (if expand then none else (al.find? (·.1 == t)).map (·.2)) with
  | some a => s!"_D_{a}"
  | none =>
    let cls := ((al.find? (·.1 == t)).map (·.2))
    let strs (xs : List String) := pyTuple (xs.map q)
    match t with
    | .bool => "(\"bool\",)"
    | .unit => "(\"unit\",)"
    | .nat => "(\"nat\",)"
    | .int => "(\"int\",)"
    | .enum _ cs => s!"(\"enum\", {strs cs}, {cls.getD "None"})"
    | .prod a b => s!"(\"prod\", {desc al a}, {desc al b})"
    | .sum a b => s!"(\"sum\", {desc al a}, {desc al b})"
    | .option a => s!"(\"option\", {desc al a})"
    | .result e a => s!"(\"result\", {desc al e}, {desc al a})"
    | .list a => s!"(\"list\", {desc al a})"
    | .named _ fs inner =>
      let recD (fs : List String) (ts : List Ty) (c : Option String) : String :=
        s!"(\"rec\", {strs fs}, {pyTuple (ts.map (desc al ·))}, {c.getD "None"}, {strs (fs.map snake)})"
      if t.isVariant then
        let leaves := (inner.alternatives fs.length).getD []
        let alts := (fs.zip leaves).map fun (c, l) => match l with
          | .named _ lfs li => match li.components lfs.length with
            | some ts => recD lfs ts (cls.map (· ++ capFirst c))
            | none => desc al li
          | l => desc al l
        s!"(\"var\", {strs fs}, {pyTuple alts})"
      else match inner.components fs.length with
        | some ts => recD fs ts cls
        | none => desc al inner

/-- Class declarations of the façade. -/
def apiTypeDecls (al : List (Ty × String)) : List String :=
  al.filterMap fun (t, a) =>
    let fields (fs : List String) (ts : List Ty) : String :=
      String.join ((fs.zip ts).map fun (f, ft) => s!"\n    {snake f}: {(apiPy al "" ft).getD "Any"}")
    match t with
    | .enum n cs =>
      some (s!"class {a}(Enum):\n    \"\"\"Lean enum {n}.\"\"\"\n" ++
        String.join (cs.map fun c => s!"\n    {upperSnake c} = {q c}"))
    | .named n fs inner =>
      if t.isVariant then
        let ctors := (ctorsOf t).getD []
        some ("\n\n\n".intercalate (ctors.map fun (c, cfs, cts) =>
            s!"@dataclass(frozen=True)\nclass {a}{capFirst c}:\n    \"\"\"Constructor {c} of the Lean inductive {n}.\"\"\"" ++
            (if cfs.isEmpty then "" else "\n") ++ fields cfs cts) ++
          s!"\n\n\n{a} = Union[{", ".intercalate (ctors.map fun (c, _, _) => a ++ capFirst c)}]")
      else
        let ts := (inner.components fs.length).getD []
        some (s!"@dataclass(frozen=True)\nclass {a}:\n    \"\"\"Lean structure {n}.\"\"\"" ++
          (if fs.isEmpty then "" else "\n") ++ fields fs ts)
    | _ => none

/-- Names of the façade, for generators that build on it (ADR-0047). -/
structure Facade where
  aliases : List (Ty × String) := []
  /-- Definition id ↦ façade function (or constant) name. -/
  fns : List (String × String) := []
  /-- Class name ↦ (encode function, decode function). -/
  codecs : List (String × String × String) := []
  deriving Inhabited

def nestArgs : List String → String
  | [] => "None"
  | [x] => x
  | x :: rest => s!"({x}, {nestArgs rest})"

/-- Façade classes, descriptors, functions, JSON codecs and the tables. -/
def emitFacade (defs : List Def) (fnNames : List String) : Except String (List String × Facade) := do
  let exported := defs.filter (·.export_)
  let shorts := exported.map fun d => snake (TSApi.lastComp d.id)
  let reserved := fnNames ++ shorts
  let al := apiAliases reserved (exported.flatMap fun d => TSApi.userTypes d.param ++ TSApi.userTypes d.result)
  let descDecls := al.map fun (t, a) => s!"_D_{a}: Any = {desc al t (expand := true)}"
  let mut out : List String := []
  let mut entries : List String := []
  let mut table : List String := []
  let mut fns : List (String × String) := []
  let mut taken := reserved ++ al.map (·.2) ++
    al.flatMap fun (t, a) => if t.isVariant then ((ctorsOf t).getD []).map fun (c, _, _) => a ++ capFirst c else []
  for d in exported do
    let fn ← pyName d.id
    let sigs := s!"_A_{fn}: Any = {desc al d.param}\n_R_{fn}: Any = {desc al d.result}"
    entries := entries ++ [s!"    {q fn}: lambda j: _enc(_R_{fn}, {fn}(_dec(_A_{fn}, j))),"]
    let short := snake (TSApi.lastComp d.id)
    let facade : Option String := do
      let names ← d.paramNames
      let cs ← if names.isEmpty then (if d.param == .unit then some [] else none) else d.param.components names.length
      let r ← apiPy al "" d.result
      let pts ← cs.mapM (apiPy al "")
      if !isPyIdent short || (shorts.filter (· == short)).length > 1 || fnNames.contains short || al.any (·.2 == short) then none
      let ids := (names.zip (List.range names.length)).map fun (n, i) =>
        let s := snake n
        if TSApi.isIdent n && (isPyIdent s || pyUsed.contains s) && s != "arg" && s != fn && s != short &&
            ((names.map snake).filter (· == s)).length == 1 then s else s!"a{i}"
      let doc := s!"\"\"\"{d.id} with named types (façade over {fn}; not verified, ADR-0030).\"\"\""
      if cs.isEmpty then
        return s!"#: {d.id} with named types (façade over {fn}; not verified, ADR-0030).\n{short}: {r} = _from_wire(_R_{fn}, {fn}(None))"
      else
        let ps := ", ".intercalate ((ids.zip pts).map fun (x, t) => s!"{x}: {t}")
        return s!"def {short}({ps}) -> {r}:\n    {doc}\n    _r: {r} = _from_wire(_R_{fn}, {fn}(_to_wire(_A_{fn}, {nestArgs ids})))\n    return _r"
    match facade with
    | some src =>
      out := out ++ [sigs, src]
      fns := fns ++ [(d.id, short)]
      let n := (d.paramNames.getD []).length
      let call := if n == 0 then short else s!"{short}(*_unnest({n}, _from_wire(_A_{fn}, _dec(_A_{fn}, j))))"
      let chk := if n == 0 then s!"(_dec(_A_{fn}, j), " else "("
      let fin := if n == 0 then ")[1]" else ")"
      table := table ++ [s!"    {q fn}: lambda j: {chk}_enc(_R_{fn}, _to_wire(_R_{fn}, {call})){fin},"]
    | none =>
      out := out ++ [sigs, s!"# API: no short name for {d.id}; use {fn}."]
  taken := taken ++ fns.map (·.2)
  -- JSON (wire format, as in the fixtures) for every named type
  let mut codecs : List String := []
  let mut codecNames : List (String × String × String) := []
  for (_, a) in al do
    let (enc, dec) := (s!"encode_{snake a}", s!"decode_{snake a}")
    if taken.contains enc || taken.contains dec || !isPyIdent enc || !isPyIdent dec then continue
    taken := taken ++ [enc, dec]
    codecNames := codecNames ++ [(a, enc, dec)]
    codecs := codecs ++ [s!"def {enc}(v: {a}) -> Any:\n    \"\"\"{a} -> the JSON value format of the fixtures (json.dumps gives the text). Not verified.\"\"\"\n    return _enc(_D_{a}, _to_wire(_D_{a}, v))",
      s!"def {dec}(j: Any) -> {a}:\n    \"\"\"{a} from the JSON value format (from json.loads); malformed input raises ValueError. Not verified.\"\"\"\n    _r: {a} = _from_wire(_D_{a}, _dec(_D_{a}, j))\n    return _r"]
  let entriesSrc := "#: Decodes a JSON argument (domainc value format), runs the function and\n#: encodes the result. Malformed or negative-Nat input raises ValueError.\nENTRIES: Dict[str, Callable[[Any], Any]] = {\n" ++
    "\n".intercalate entries ++ (if entries.isEmpty then "" else "\n") ++ "}"
  let tableSrc := "#: Runs a function through its façade: the JSON argument is decoded, converted\n#: to the named types, passed to the façade function, and the result converted\n#: back and encoded (for tests and tooling).\nAPI: Dict[str, Callable[[Any], Any]] = {\n" ++
    "\n".intercalate table ++ (if table.isEmpty then "" else "\n") ++ "}"
  return (apiTypeDecls al ++ descDecls ++ out ++ codecs ++ [entriesSrc, tableSrc],
    { aliases := al, fns, codecs := codecNames })

def prelude : String := (include_str "py_prelude.py").trimRight

/-- Every name of a type must be printable inside a Python string literal. -/
partial def checkTy : Ty → Except String Unit
  | .enum n cs => do
    unless cs.all TSApi.isIdent do throw s!"enum {n}: a constructor is not an ASCII identifier"
  | .named n fs t => do
    unless fs.all TSApi.isIdent do throw s!"type {n}: a field or constructor is not an ASCII identifier"
    checkTy t
  | .prod a b | .sum a b | .result a b => do checkTy a; checkTy b
  | .option a | .list a => checkTy a
  | _ => pure ()

def emitModuleWithFacade (v : DomainC.Verification.VerifiedIR) : Except String (String × Facade) := do
  for d in v.defs do checkTy d.param; checkTy d.result
  let act : M Unit := do
    for d in v.defs.filter (·.export_) do
      let fn ← StateT.lift (pyName d.id)
      let key := (d.id, d.param, d.result, d.body.erase)
      if let some (_, k) := (← get).owners.find? (·.1 == fn) then
        unless k == key do throw s!"name collision for '{d.id}'"
      modify fun st => { st with owners := (st.owners.filter (·.1 != fn)).push (fn, key) }
      let src ← fnSource fn d.param d.result d.body
      modify fun st => { st with fns := (st.fns.filter (·.1 != fn)).push (fn, src) }
  let ((), st) ← act.run {}
  let (api, facade) ← emitFacade v.defs (st.fns.toList.map (·.1))
  let header := s!"# Code generated by domainc from IR module {v.entry}. DO NOT EDIT.\n# Not formally verified (backend/emission not_verified); checked by fixtures.\nfrom __future__ import annotations\n\n" ++ prelude
  return ("\n\n\n".intercalate ([header] ++ st.fns.toList.map (·.2) ++ api) ++ "\n", facade)

def emitModule (v : DomainC.Verification.VerifiedIR) : Except String String :=
  (·.1) <$> emitModuleWithFacade v

end DomainC.Backend.PythonIR
