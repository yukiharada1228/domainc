import DomainC.IR.Json
import DomainC.Verification.Gate
import DomainC.Backend.TSApi
/-!
# Rust backend for pure IR logic (#67)

`std`-only Rust: a small arbitrary-precision `BigInt` and a minimal JSON
reader are bundled in the prelude (randomised tests against Python cover
the arithmetic). Code is expression-oriented (`if`, `match`, blocks and
`fold` are expressions); values are cloned on every read. Not formally
verified; checked by the testgen fixtures (Lean reference).
-/
namespace DomainC.Backend.RustIR
open DomainC.IR

def q (s : String) : String := "\"" ++ s ++ "\""

partial def tyRs : Ty → String
  | .bool => "bool"
  | .unit => "()"
  | .nat | .int => "BigInt"
  | .enum _ _ => "&'static str"
  | .prod a b => s!"({tyRs a}, {tyRs b})"
  | .sum a b => s!"Sum<{tyRs a}, {tyRs b}>"
  | .option a => s!"Option<{tyRs a}>"
  | .result e a => s!"Result<{tyRs a}, {tyRs e}>"
  | .named _ _ t => tyRs t
  | .list a => s!"Vec<{tyRs a}>"

structure St where
  fns : Array (String × String) := #[]
  owners : Array (String × (String × Ty × Ty × UExpr)) := #[]
  codecs : Array (Ty × Nat) := #[]
  codecSrc : Array String := #[]
  apiConvs : Array (Ty × Nat) := #[]
  apiSrc : Array String := #[]

abbrev M := StateT St (Except String)

def rsName (id : String) : Except String String := do
  let n := "f_" ++ id.map fun c => if c == '.' then '_' else c
  unless n.all (fun c => (c.isAlphanum || c == '_') && c.toNat < 128) do
    throw s!"IR id '{id}' cannot be mapped to a Rust identifier"
  return n

def bigLit (i : Int) : String :=
  if -4611686018427387904 < i && i < 4611686018427387904 then s!"BigInt::from_i64({i})"
  else s!"BigInt::parse({q (toString i)}).unwrap()"

def binRs {a b c : Ty} : BinOp a b c → String → String → String
  | .natAdd, x, y | .intAdd, x, y => s!"({x}).add(&({y}))"
  | .natSub, x, y => s!"nat_sub(&({x}), &({y}))"
  | .natDiv, x, y => s!"nat_div(&({x}), &({y}))"
  | .natMod, x, y => s!"nat_mod(&({x}), &({y}))"
  | .intSub, x, y => s!"({x}).sub(&({y}))"
  | .natMul, x, y | .intMul, x, y => s!"({x}).mul(&({y}))"
  | .natEq, x, y | .intEq, x, y => s!"({x}).eq_big(&({y}))"
  | .natLt, x, y | .intLt, x, y => s!"({x}).lt(&({y}))"
  | .natLe, x, y | .intLe, x, y => s!"({x}).le(&({y}))"
  | .and, x, y => s!"({x} && {y})"
  | .or, x, y => s!"({x} || {y})"
  | .boolEq, x, y => s!"({x} == {y})"

def unRs {a b : Ty} : UnOp a b → String → String
  | .not, x => s!"(!{x})"
  | .intNeg, x => s!"({x}).neg()"
  | .natToInt, x => x

/-- Types represented by Copy Rust values (enums are `&'static str`); a
transparent `named` wrapper is Copy when its payload is (#106). -/
def isCopyTy : Ty → Bool
  | .enum _ _ | .bool | .unit => true
  | .named _ _ t => isCopyTy t
  | _ => false

mutual
partial def ex {Γ : Ctx} {τ : Ty} (names : List String) (d : Nat) : Expr Γ τ → M String
  | @Expr.var _ τ x =>
    let v := (names[x.toNat]?).getD "unreachable!()"
    -- #100: Copy types (enums are `&'static str`, bool, unit) need no clone;
    -- cloning a `&'static str` in a comparison trips suspicious_double_ref_op.
    if isCopyTy τ then pure v else pure s!"{v}.clone()"
  | .litBool b => pure (if b then "true" else "false")
  | .litNat n => pure (bigLit n)
  | .litInt i => pure (bigLit i)
  | .unit => pure "()"
  | @Expr.enumLit _ _ cs i => pure (q ((cs[i.val]?).getD ""))
  | .enumEq a b => do return s!"({← ex names d a} == {← ex names d b})"
  | @Expr.let_ _ σ _ e b => do
    let v := s!"v{d}"
    return s!"\{ let {v}: {tyRs σ} = {← ex names d e}; {← ex (v :: names) (d + 1) b} }"
  | .ite c t f => do return s!"(if {← ex names d c} \{ {← ex names d t} } else \{ {← ex names d f} })"
  | .bin op a b => do return binRs op (← ex names d a) (← ex names d b)
  | .un op a => do return unRs op (← ex names d a)
  | .pair a b => do return s!"({← ex names d a}, {← ex names d b})"
  | .fst p => do return s!"({← ex names d p}).0"
  | .snd p => do return s!"({← ex names d p}).1"
  | @Expr.inl _ a b x => do return s!"Sum::<{tyRs a}, {tyRs b}>::L({← ex names d x})"
  | @Expr.inr _ b a x => do return s!"Sum::<{tyRs a}, {tyRs b}>::R({← ex names d x})"
  | .none a => pure s!"Option::<{tyRs a}>::None"
  | .some x => do return s!"Some({← ex names d x})"
  | @Expr.ok _ a e x => do return s!"Result::<{tyRs a}, {tyRs e}>::Ok({← ex names d x})"
  | @Expr.err _ e a x => do return s!"Result::<{tyRs a}, {tyRs e}>::Err({← ex names d x})"
  | .caseSum s l r => do
    let v := s!"v{d}"
    return s!"(match {← ex names d s} \{ Sum::L({v}) => {← ex (v :: names) (d + 1) l}, Sum::R({v}) => {← ex (v :: names) (d + 1) r} })"
  | .caseOption o n s => do
    let v := s!"v{d}"
    return s!"(match {← ex names d o} \{ None => {← ex names (d + 1) n}, Some({v}) => {← ex (v :: names) (d + 1) s} })"
  | .caseResult r e a => do
    let v := s!"v{d}"
    return s!"(match {← ex names d r} \{ Ok({v}) => {← ex (v :: names) (d + 1) a}, Err({v}) => {← ex (v :: names) (d + 1) e} })"
  | .nil a => pure s!"Vec::<{tyRs a}>::new()"
  | .cons x xs => do return s!"\{ let mut l = vec![{← ex names d x}]; l.extend({← ex names d xs}); l }"
  | @Expr.foldl _ a b step init xs => do
    let x := s!"x{d}"
    let acc := s!"a{d}"
    return s!"({← ex names d xs}).into_iter().fold({← ex names d init}, |{acc}: {tyRs b}, {x}: {tyRs a}| {← ex (x :: acc :: names) (d + 1) step})"
  | .wrap x => ex names d x
  | .unwrap x => ex names d x
  | @Expr.call _ σ ρ name body arg => do
    let fn ← StateT.lift (rsName name)
    let key := (name, σ, ρ, body.erase)
    match (← get).owners.find? (·.1 == fn) with
    | some (_, k) => unless k == key do throw s!"name collision for Rust function '{fn}'"
    | none =>
      modify fun st => { st with owners := st.owners.push (fn, key) }
      let src ← fnSource false fn σ ρ body
      modify fun st => { st with fns := st.fns.push (fn, src) }
    return s!"{fn}({← ex names d arg})"

partial def fnSource (pub_ : Bool) (fn : String) (σ ρ : Ty) (body : Expr [σ] ρ) : M String := do
  return s!"{if pub_ then "pub " else ""}fn {fn}(arg: {tyRs σ}) -> {tyRs ρ} \{\n    {← ex ["arg"] 0 body}\n}"
end

/-! ## JSON codecs (value format of `DomainC.IR.Value`) -/

partial def codecIdx (τ : Ty) : M Nat := do
  if let some (_, i) := (← get).codecs.find? (·.1 == τ) then return i
  let i := (← get).codecs.size
  modify fun st => { st with codecs := st.codecs.push (τ, i) }
  let T := tyRs τ
  -- #82: a variant is its nested sum
  let inner? : Option Ty := match τ with
    | .named _ _ t => if τ.isVariant then some t else none
    | _ => none
  let (dec, enc) ← if let some t := inner? then (do
      let k ← codecIdx t
      pure (s!"dec{k}(j)", s!"enc{k}(v)")) else match τ with
    | .bool => pure ("match j { Json::Bool(b) => Ok(*b), _ => Err(\"expected boolean\".into()) }", "Json::Bool(*v)")
    | .unit => pure ("match j { Json::Null => Ok(()), _ => Err(\"expected null\".into()) }", "Json::Null")
    | .nat => pure ("dec_big(j, \"$nat\", false)", "Json::Obj(vec![(\"$nat\".to_string(), Json::Str(v.to_decimal()))])")
    | .int => pure ("dec_big(j, \"$int\", true)", "Json::Obj(vec![(\"$int\".to_string(), Json::Str(v.to_decimal()))])")
    | .enum _ cs =>
      let arms := " ".intercalate (cs.map fun c => s!"{q c} => Ok({q c}),")
      pure (s!"match j \{ Json::Str(s) => match s.as_str() \{ {arms} _ => Err(\"bad enum value\".into()) }, _ => Err(\"expected enum string\".into()) }", "Json::Str(v.to_string())")
    | .prod a b => do
      let ia ← codecIdx a
      let ib ← codecIdx b
      pure (s!"match j \{ Json::Arr(xs) if xs.len() == 2 => Ok((dec{ia}(&xs[0])?, dec{ib}(&xs[1])?)), _ => Err(\"expected pair\".into()) }",
            s!"Json::Arr(vec![enc{ia}(&v.0), enc{ib}(&v.1)])")
    | .sum a b => do
      let ia ← codecIdx a
      let ib ← codecIdx b
      pure (s!"match tagged(j, \"value\") \{ Some((\"Inl\", Some(x))) => Ok(Sum::L(dec{ia}(x)?)), Some((\"Inr\", Some(x))) => Ok(Sum::R(dec{ib}(x)?)), _ => Err(\"bad sum\".into()) }",
            s!"match v \{ Sum::L(x) => Json::Obj(vec![(\"_tag\".into(), Json::Str(\"Inl\".into())), (\"value\".into(), enc{ia}(x))]), Sum::R(x) => Json::Obj(vec![(\"_tag\".into(), Json::Str(\"Inr\".into())), (\"value\".into(), enc{ib}(x))]) }")
    | .option a => do
      let ia ← codecIdx a
      pure (s!"match tagged(j, \"value\") \{ Some((\"None\", None)) => Ok(None), Some((\"Some\", Some(x))) => Ok(Some(dec{ia}(x)?)), _ => Err(\"bad option\".into()) }",
            s!"match v \{ None => Json::Obj(vec![(\"_tag\".into(), Json::Str(\"None\".into()))]), Some(x) => Json::Obj(vec![(\"_tag\".into(), Json::Str(\"Some\".into())), (\"value\".into(), enc{ia}(x))]) }")
    | .result e a => do
      let ie ← codecIdx e
      let ia ← codecIdx a
      pure (s!"if let Some((\"Ok\", Some(x))) = tagged(j, \"value\") \{ return Ok(Ok(dec{ia}(x)?)); }\n    if let Some((\"Error\", Some(x))) = tagged(j, \"error\") \{ return Ok(Err(dec{ie}(x)?)); }\n    Err(\"bad result\".into())",
            s!"match v \{ Ok(x) => Json::Obj(vec![(\"_tag\".into(), Json::Str(\"Ok\".into())), (\"value\".into(), enc{ia}(x))]), Err(x) => Json::Obj(vec![(\"_tag\".into(), Json::Str(\"Error\".into())), (\"error\".into(), enc{ie}(x))]) }")
    | .named _ fs t => do
      let some cs := t.components fs.length | throw "record shape"
      let idxs ← cs.mapM codecIdx
      let n := fs.length
      let path (i : Nat) : String :=
        if n == 1 then "" else String.join ((List.range (min i (n - 1))).map fun _ => ".1") ++ (if i < n - 1 then ".0" else "")
      let rec build (i : Nat) : List Nat → String
        | [] => "()"
        | [k] => s!"dec{k}(j.get({q (fs.getD i "")}).unwrap())?"
        | k :: ks => s!"(dec{k}(j.get({q (fs.getD i "")}).unwrap())?, {build (i + 1) ks})"
      let keys := ", ".intercalate (fs.map q)
      let encs := ", ".intercalate (((List.range n).zip (fs.zip idxs)).map fun (i, (f, k)) => s!"({q f}.to_string(), enc{k}(&v{path i}))")
      pure (s!"if !j.exact(&[{keys}]) \{ return Err(\"bad record\".into()); }\n    Ok({build 0 idxs})",
            s!"Json::Obj(vec![{encs}])")
    | .list a => do
      let ia ← codecIdx a
      pure (s!"match j \{ Json::Arr(xs) => xs.iter().map(|x| dec{ia}(x)).collect(), _ => Err(\"expected array\".into()) }",
            s!"Json::Arr(v.iter().map(|x| enc{ia}(x)).collect())")
  let src := s!"fn dec{i}(j: &Json) -> Result<{T}, String> \{\n    {dec}\n}\nfn enc{i}(v: &{T}) -> Json \{\n    {enc}\n}"
  modify fun st => { st with codecSrc := st.codecSrc.push src }
  return i

/-! ## Application API façade (#156, ADR-0040)

Named Rust types (structs for records, enums for Lean enums and variants)
and one function per exported definition taking the Lean parameters by
reference. A façade function converts to the wire representation, calls the
generated function and converts back; it adds no semantics and is NOT
verified (ADR-0030). -/

def capFirst (s : String) : String :=
  match s.toList with
  | c :: cs => String.mk (c.toUpper :: cs)
  | [] => s

def rsKeywords : List String :=
  ["as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn",
   "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self",
   "Self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while", "abstract",
   "become", "box", "do", "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try",
   "union"]

def isRsIdent (n : String) : Bool :=
  match n.toList with
  | c :: cs => c.isAlpha && c.toNat < 128 && cs.all fun d => (d.isAlphanum || d == '_') && d.toNat < 128
  | [] => false

def okName (n : String) : Bool := isRsIdent n && !rsKeywords.contains n

def ctorsOf (t : Ty) : List (String × List String × List Ty) :=
  match t with
  | .named _ cs inner =>
    let leaves := (inner.alternatives cs.length).getD []
    (cs.zip leaves).map fun (c, l) => match l with
      | .named _ fs li => (c, fs, (li.components fs.length).getD [])
      | _ => (c, [], [])
  | _ => []

def apiAliases (reserved : List String) (tys : List Ty) : List (Ty × String) := Id.run do
  let found := tys.eraseDups
  let mut out : List (Ty × String) := []
  let mut taken := reserved
  for t in found do
    let some n := TSApi.tyName t | continue
    if (found.filter fun u => TSApi.tyName u == some n).length != 1 then continue
    let ok : Bool := match t with
      | .named _ fs _ => if t.isVariant then
          (ctorsOf t).all (fun (c, cfs, _) => okName (capFirst c) && cfs.all okName && cfs.eraseDups.length == cfs.length) &&
            ((ctorsOf t).map fun (c, _, _) => capFirst c).eraseDups.length == (ctorsOf t).length
        else fs.all okName && fs.eraseDups.length == fs.length
      | .enum _ cs => cs.all (okName ∘ capFirst) && (cs.map capFirst).eraseDups.length == cs.length
      | _ => true
    if !ok then continue
    match ([capFirst (TSApi.lastComp n), capFirst (TSApi.mangle n)].find? fun a => okName a && !taken.contains a) with
    | some a => out := out ++ [(t, a)]; taken := taken ++ [a]
    | none => pure ()
  return out

partial def apiRs (al : List (Ty × String)) : Ty → Option String
  | .bool => some "bool"
  | .unit => some "()"
  | .nat | .int => some "BigInt"
  | t@(.enum _ _) => some (((al.find? (·.1 == t)).map (·.2)).getD "&'static str")
  | .prod a b => do return s!"({← apiRs al a}, {← apiRs al b})"
  | .sum a b => do return s!"Sum<{← apiRs al a}, {← apiRs al b}>"
  | .option a => do return s!"Option<{← apiRs al a}>"
  | .result e a => do return s!"Result<{← apiRs al a}, {← apiRs al e}>"
  | .list a => do return s!"Vec<{← apiRs al a}>"
  | t@(.named _ _ _) => (al.find? (·.1 == t)).map (·.2)

partial def plainTy (al : List (Ty × String)) : Ty → Bool
  | t@(.enum _ _) => !(al.any (·.1 == t))
  | .named _ _ _ => false
  | .prod a b | .sum a b | .result a b => plainTy al a && plainTy al b
  | .option a | .list a => plainTy al a
  | _ => true

/-- Reference to component `i` of `n` of the right-nested tuple behind the
reference `base`. -/
def compRef (base : String) (n i : Nat) : String :=
  if n ≤ 1 then base else
  "&(*" ++ base ++ ")" ++ String.join ((List.range (min i (n - 1))).map fun _ => ".1") ++ (if i < n - 1 then ".0" else "")

mutual
/-- Owned wire value from a reference `x : &apiRs t`. -/
partial def toW (al : List (Ty × String)) (t : Ty) (x : String) : M String := do
  if plainTy al t then return s!"({x}).clone()"
  return s!"to_w{← apiConv al t}({x})"
/-- Owned application value from a reference `x : &tyRs t`. -/
partial def fromW (al : List (Ty × String)) (t : Ty) (x : String) : M String := do
  if plainTy al t then return s!"({x}).clone()"
  return s!"from_w{← apiConv al t}({x})"
/-- Owned nested wire tuple (wire type `w`) from component references. -/
partial def buildTuple (al : List (Ty × String)) (w : Ty) (cs : List Ty) (xs : List String) : M String := do
  match cs, xs, w with
  | [], _, _ => return "()"
  | [c], [x], _ => toW al c x
  | c :: cs', x :: xs', .prod _ b => return s!"({← toW al c x}, {← buildTuple al b cs' xs'})"
  | _, _, _ => throw "façade: component count"
partial def apiConv (al : List (Ty × String)) (t : Ty) : M Nat := do
  if let some (_, i) := (← get).apiConvs.find? (·.1 == t) then return i
  let i := (← get).apiConvs.size
  modify fun st => { st with apiConvs := st.apiConvs.push (t, i) }
  let some A := apiRs al t | throw "façade: unnamed type"
  let W := tyRs t
  let (toB, fromB) ← match t with
    | .enum _ cs =>
      pure ("match v { " ++ " ".intercalate (cs.map fun c => s!"{A}::{capFirst c} => {q c},") ++ " }",
            "match *v { " ++ " ".intercalate (cs.map fun c => s!"{q c} => {A}::{capFirst c},") ++ s!" _ => unreachable!(\"domainc: bad {A} value\") }")
    | .prod a b => do
      pure (s!"({← toW al a "&v.0"}, {← toW al b "&v.1"})", s!"({← fromW al a "&v.0"}, {← fromW al b "&v.1"})")
    | .sum a b => do
      pure (s!"match v \{ Sum::L(x) => Sum::L({← toW al a "x"}), Sum::R(x) => Sum::R({← toW al b "x"}) }",
            s!"match v \{ Sum::L(x) => Sum::L({← fromW al a "x"}), Sum::R(x) => Sum::R({← fromW al b "x"}) }")
    | .option a => do
      pure (s!"v.as_ref().map(|x| {← toW al a "x"})", s!"v.as_ref().map(|x| {← fromW al a "x"})")
    | .result e a => do
      pure (s!"match v \{ Ok(x) => Ok({← toW al a "x"}), Err(x) => Err({← toW al e "x"}) }",
            s!"match v \{ Ok(x) => Ok({← fromW al a "x"}), Err(x) => Err({← fromW al e "x"}) }")
    | .list a => do
      pure (s!"v.iter().map(|x| {← toW al a "x"}).collect()", s!"v.iter().map(|x| {← fromW al a "x"}).collect()")
    | t'@(.named _ fs inner) =>
      if t'.isVariant then do
        let ctors := ctorsOf t'
        let n := ctors.length
        let leaves := (inner.alternatives n).getD []
        let leafW (k : Nat) : Ty := match leaves[k]? with
          | some (.named _ _ li) => li
          | some l => l
          | none => .unit
        let mut toArms : List String := []
        let mut fromArms : List String := []
        for ((c, cfs, cts), k) in ctors.zip (List.range n) do
          let val ← buildTuple al (leafW k) cts cfs
          let mut inj := if k + 1 == n then val else s!"Sum::L({val})"
          for _ in List.range k do inj := s!"Sum::R({inj})"
          toArms := toArms ++ [s!"        {A}::{capFirst c} \{ {", ".intercalate cfs} } => {inj},"]
          let flds ← (cfs.zip cts |>.zip (List.range cfs.length)).mapM fun ((f, ct), j) => do
            pure s!"{f}: {← fromW al ct (compRef "x" cfs.length j)}"
          let flds := if cfs.isEmpty then "" else " " ++ ", ".intercalate flds ++ " "
          fromArms := fromArms ++ [s!"{A}::{capFirst c} \{{flds}}"]
        -- nested match over the sum: L at depth k is constructor k; the last is R^(n-1)
        let rec nest : Nat → List String → String
          | _, [] => "unreachable!()"
          | _, [lit] => s!"\{ let x = x; {lit} }"
          | d, lit :: rest => s!"match x \{ Sum::L(x) => {lit}, Sum::R(x) => {nest (d + 1) rest} }"
        let fromE := if n == 1 then s!"\{ let x = v; {fromArms.headD ""} }" else s!"\{ let x = v; {nest 0 fromArms} }"
        pure ("match v {\n" ++ "\n".intercalate toArms ++ "\n    }", fromE)
      else do
        let cs := (inner.components fs.length).getD []
        let toE ← buildTuple al inner cs (fs.map fun f => s!"&v.{f}")
        let flds ← (fs.zip cs |>.zip (List.range fs.length)).mapM fun ((f, c), j) => do
          pure s!"{f}: {← fromW al c (compRef "v" fs.length j)}"
        pure (toE, s!"{A} \{ {", ".intercalate flds} }")
    | _ => throw "façade: unexpected type"
  let src := s!"fn to_w{i}(v: &{A}) -> {W} \{\n    {toB}\n}\nfn from_w{i}(v: &{W}) -> {A} \{\n    {fromB}\n}"
  modify fun st => { st with apiSrc := st.apiSrc.push src }
  return i
end

def apiTypeDecls (al : List (Ty × String)) : List String :=
  al.filterMap fun (t, a) => match t with
    | .enum n cs =>
      some (s!"/// The Lean enum `{n}`.\n#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub enum {a} \{\n" ++
        String.join (cs.map fun c => s!"    {capFirst c},\n") ++ "}")
    | .named n fs inner =>
      if t.isVariant then
        some (s!"/// The Lean inductive `{n}`.\n#[derive(Clone, Debug, PartialEq)]\npub enum {a} \{\n" ++
          String.join ((ctorsOf t).map fun (c, cfs, cts) =>
            if cfs.isEmpty then s!"    {capFirst c} \{},\n"
            else s!"    {capFirst c} \{ " ++ ", ".intercalate ((cfs.zip cts).map fun (f, ct) => s!"{f}: {(apiRs al ct).getD "()"}") ++ " },\n") ++ "}")
      else
        let cs := (inner.components fs.length).getD []
        some (s!"/// The Lean structure `{n}`.\n#[derive(Clone, Debug, PartialEq)]\npub struct {a} \{\n" ++
          String.join ((fs.zip cs).map fun (f, c) => s!"    pub {f}: {(apiRs al c).getD "()"},\n") ++ "}")
    | _ => none

def preludeFns : List String :=
  ["trim", "cmp_mag", "add_mag", "sub_mag", "mul_mag", "nat_sub", "shl1_mag", "divmod_mag", "nat_div", "nat_mod",
   "quote", "skip_ws", "parse_value", "parse_str", "dec_big", "tagged", "call_entry", "call_api", "main"]

def emitFacade (defs : List Def) : M (List String) := do
  let exported := defs.filter (·.export_)
  let shorts := exported.map fun d => TSApi.lastComp d.id
  let reserved := ["BigInt", "Sum", "Json", "Ordering", "Option", "Result", "Vec", "String", "Some", "None", "Ok", "Err", "Box"]
  let al := apiAliases reserved (exported.flatMap fun d => TSApi.userTypes d.param ++ TSApi.userTypes d.result)
  let mut out : List String := []
  let mut arms : List String := []
  for d in exported do
    let some names := d.paramNames | continue
    let short := TSApi.lastComp d.id
    let fn ← StateT.lift (rsName d.id)
    let comps := if names.isEmpty then (if d.param == .unit then some [] else none) else d.param.components names.length
    let some cs := comps | continue
    let some r := apiRs al d.result | continue
    let some pts := cs.mapM (apiRs al) | continue
    -- generated helpers are f_*, dec<N>, enc<N>, to_w<N>, from_w<N>
    let helper := short.startsWith "f_" || ["dec", "enc", "to_w", "from_w"].any fun p =>
      short.startsWith p && (short.drop p.length).length > 0 && (short.drop p.length).all Char.isDigit
    if !okName short || preludeFns.contains short || helper || (shorts.filter (· == short)).length > 1 then
      out := out ++ [s!"// API: no short name for {d.id}; use {fn}."]
      continue
    let ids := (names.zip (List.range names.length)).map fun (n, i) =>
      if okName n && (names.filter (· == n)).length == 1 && n != short then n else s!"a{i}"
    let wireArg ← if cs.isEmpty then pure "()" else buildTuple al d.param cs ids
    let res ← fromW al d.result "&r"
    -- #164: list parameters are taken as slices
    let isList := fun (t : Ty) => match t with | .list _ => true | _ => false
    let ps := ", ".intercalate (((ids.zip pts).zip cs).map fun ((x, t), c) =>
      if isList c then s!"{x}: &[{(t.drop 4).dropRight 1}]" else s!"{x}: &{t}")
    let owned := String.join ((ids.zip cs).filterMap fun (x, c) => if isList c then some s!"    let {x} = &{x}.to_vec();\n" else none)
    out := out ++ [s!"/// `{d.id}` with named types (façade over `{fn}`; not verified, ADR-0030).\npub fn {short}({ps}) -> {r} \{\n{owned}    let r = {fn}({wireArg});\n    {res}\n}"]
    let ip ← codecIdx d.param
    let ir ← codecIdx d.result
    let args ← (cs.zip (List.range cs.length)).mapM fun (c, j) => do pure s!"&{← fromW al c (compRef "a" cs.length j)}"
    let back ← toW al d.result "&r"
    let tsn := d.id.map fun c => if c == '.' then '_' else c
    arms := arms ++ [s!"        {q tsn} => Some(dec{ip}(j).map(|a| \{ let a = &a; let r = {short}({", ".intercalate args}); enc{ir}(&{back}) })),"]
  -- #163: JSON (wire format, as in the fixtures) for every named type
  let snake := fun (a : String) => String.mk (a.toList.zipIdx.flatMap fun (c, i) =>
    if c.isUpper then (if i == 0 then [c.toLower] else ['_', c.toLower]) else [c])
  let taken := preludeFns ++ shorts
  let mut codecs : List String := []
  for (t, a) in al do
    let (enc, dec) := (s!"encode_{snake a}", s!"decode_{snake a}")
    if taken.contains enc || taken.contains dec then continue
    let c ← codecIdx t
    let toE ← toW al t "v"
    let fromE ← fromW al t "&w"
    codecs := codecs ++ [s!"/// `{a}` to the JSON value format of the fixtures (`Json::dump` gives the text).
pub fn {enc}(v: &{a}) -> Json \{
    enc{c}(&{toE})
}
/// `{a}` from the JSON value format (`Json::parse` reads the text).
pub fn {dec}(j: &Json) -> Result<{a}, String> \{
    let w = dec{c}(j)?;
    Ok({fromE})
}"]
  let table := "/// Run an entry through its façade: decode, convert to the named types, call,\n/// convert back and encode (for tests and tooling).\npub fn call_api(name: &str, j: &Json) -> Option<Result<Json, String>> {\n    match name {\n" ++ "\n".intercalate arms ++ (if arms.isEmpty then "" else "\n") ++ "        _ => None,\n    }\n}"
  return apiTypeDecls al ++ out ++ codecs ++ [table]

def prelude : String := (include_str "rs_prelude.rs").trimRight

def emitModule (v : DomainC.Verification.VerifiedIR) : Except String String := do
  let act : M (List String × List String) := do
    let mut arms := []
    for d in v.defs.filter (·.export_) do
      let fn ← StateT.lift (rsName d.id)
      let key := (d.id, d.param, d.result, d.body.erase)
      if let some (_, k) := (← get).owners.find? (·.1 == fn) then
        unless k == key do throw s!"name collision for '{d.id}'"
      modify fun st => { st with owners := (st.owners.filter (·.1 != fn)).push (fn, key) }
      let src ← fnSource true fn d.param d.result d.body
      modify fun st => { st with fns := (st.fns.filter (·.1 != fn)).push (fn, src) }
      let ip ← codecIdx d.param
      let ir ← codecIdx d.result
      let tsn := d.id.map fun c => if c == '.' then '_' else c
      arms := arms ++ [s!"        {q tsn} => Some(dec{ip}(j).map(|a| enc{ir}(&{fn}(a)))),"]
    let api ← emitFacade v.defs
    return (arms, api)
  let ((arms, api), st) ← act.run {}
  let header := s!"// Code generated by domainc from IR module {v.entry}. DO NOT EDIT.\n// Not formally verified (backend/emission not_verified); checked by fixtures."
  let table := "/// Decode a JSON argument (domainc value format), run the entry, encode the result.\n/// Malformed or negative-Nat input is an error; unknown names give None.\npub fn call_entry(name: &str, j: &Json) -> Option<Result<Json, String>> {\n    match name {\n" ++ "\n".intercalate arms ++ "\n        _ => None,\n    }\n}"
  return "\n\n".intercalate ([header, prelude] ++ st.fns.toList.map (·.2) ++ st.codecSrc.toList ++ [table] ++ api ++ st.apiSrc.toList) ++ "\n"

end DomainC.Backend.RustIR
