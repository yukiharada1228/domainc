import DomainC.IR.Json
import DomainC.Verification.Gate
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

def prelude : String := (include_str "rs_prelude.rs").trimRight

def emitModule (v : DomainC.Verification.VerifiedIR) : Except String String := do
  let act : M (List String) := do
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
    return arms
  let (arms, st) ← act.run {}
  let header := s!"// Code generated by domainc from IR module {v.entry}. DO NOT EDIT.\n// Not formally verified (backend/emission not_verified); checked by fixtures."
  let table := "/// Decode a JSON argument (domainc value format), run the entry, encode the result.\n/// Malformed or negative-Nat input is an error; unknown names give None.\npub fn call_entry(name: &str, j: &Json) -> Option<Result<Json, String>> {\n    match name {\n" ++ "\n".intercalate arms ++ "\n        _ => None,\n    }\n}"
  return "\n\n".intercalate ([header, prelude] ++ st.fns.toList.map (·.2) ++ st.codecSrc.toList ++ [table]) ++ "\n"

end DomainC.Backend.RustIR
