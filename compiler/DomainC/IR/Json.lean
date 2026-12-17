import Lean.Data.Json
import DomainC.IR.Untyped
/-!
# IR serialisation (format version 1)

- Every module carries `irVersion` and every definition a stable `id`.
- Nat/Int literals are decimal strings (ADR-0006), never JSON numbers, so no
  precision is lost beyond 2^53.
- `loadModule` re-type-checks every definition against its declared types.
-/
namespace DomainC.IR
open Lean

def irVersion : Nat := 2

partial def Ty.toJson : Ty → Json
  | .bool => Json.mkObj [("t", "bool")]
  | .unit => Json.mkObj [("t", "unit")]
  | .nat => Json.mkObj [("t", "nat")]
  | .int => Json.mkObj [("t", "int")]
  | .enum n cs => Json.mkObj [("t", "enum"), ("name", n), ("ctors", Json.arr (cs.toArray.map Json.str))]
  | .prod a b => Json.mkObj [("t", "prod"), ("a", a.toJson), ("b", b.toJson)]
  | .sum a b => Json.mkObj [("t", "sum"), ("a", a.toJson), ("b", b.toJson)]
  | .option a => Json.mkObj [("t", "option"), ("a", a.toJson)]
  | .result e a => Json.mkObj [("t", "result"), ("e", e.toJson), ("a", a.toJson)]
  | .named n fs t => Json.mkObj [("t", "named"), ("name", n), ("fields", Json.arr (fs.toArray.map Json.str)), ("a", t.toJson)]
  | .list a => Json.mkObj [("t", "list"), ("a", a.toJson)]

partial def Ty.fromJson (j : Json) : Except String Ty := do
  let t ← j.getObjValAs? String "t"
  let sub (k : String) : Except String Ty := do Ty.fromJson (← j.getObjVal? k)
  match t with
  | "bool" => pure .bool | "unit" => pure .unit | "nat" => pure .nat | "int" => pure .int
  | "enum" => pure (.enum (← j.getObjValAs? String "name") (← j.getObjValAs? (List String) "ctors"))
  | "prod" => pure (.prod (← sub "a") (← sub "b"))
  | "sum" => pure (.sum (← sub "a") (← sub "b"))
  | "option" => pure (.option (← sub "a"))
  | "result" => pure (.result (← sub "e") (← sub "a"))
  | "list" => pure (.list (← sub "a"))
  | "named" => pure (.named (← j.getObjValAs? String "name") (← j.getObjValAs? (List String) "fields") (← sub "a"))
  | other => throw s!"unknown IR type tag '{other}'"

def parseNatStr (s : String) : Except String Nat :=
  if !s.isEmpty && s.all Char.isDigit && (s == "0" || s.front != '0') then pure s.toNat!
  else throw s!"invalid decimal Nat literal '{s}'"

def parseIntStr (s : String) : Except String Int :=
  if s.startsWith "-" then do
    let n ← parseNatStr (s.drop 1)
    if n == 0 then throw "'-0' is not canonical" else pure (-(n : Int))
  else (Int.ofNat ·) <$> parseNatStr s

partial def UExpr.toJson : UExpr → Json
  | .var i => Json.mkObj [("k", "var"), ("i", i)]
  | .litBool b => Json.mkObj [("k", "bool"), ("v", b)]
  | .litNat n => Json.mkObj [("k", "nat"), ("v", toString n)]
  | .litInt i => Json.mkObj [("k", "int"), ("v", toString i)]
  | .unit => Json.mkObj [("k", "unit")]
  | .enumLit t i => Json.mkObj [("k", "enumLit"), ("type", t.toJson), ("i", i)]
  | .enumEq a b => Json.mkObj [("k", "enumEq"), ("a", a.toJson), ("b", b.toJson)]
  | .let_ e b => Json.mkObj [("k", "let"), ("e", e.toJson), ("body", b.toJson)]
  | .ite c t f => Json.mkObj [("k", "if"), ("c", c.toJson), ("t", t.toJson), ("f", f.toJson)]
  | .bin op a b => Json.mkObj [("k", "bin"), ("op", op), ("a", a.toJson), ("b", b.toJson)]
  | .un op a => Json.mkObj [("k", "un"), ("op", op), ("a", a.toJson)]
  | .pair a b => Json.mkObj [("k", "pair"), ("a", a.toJson), ("b", b.toJson)]
  | .fst p => Json.mkObj [("k", "fst"), ("p", p.toJson)]
  | .snd p => Json.mkObj [("k", "snd"), ("p", p.toJson)]
  | .inl b x => Json.mkObj [("k", "inl"), ("other", b.toJson), ("x", x.toJson)]
  | .inr a x => Json.mkObj [("k", "inr"), ("other", a.toJson), ("x", x.toJson)]
  | .caseSum s l r => Json.mkObj [("k", "caseSum"), ("s", s.toJson), ("l", l.toJson), ("r", r.toJson)]
  | .none a => Json.mkObj [("k", "none"), ("type", a.toJson)]
  | .some x => Json.mkObj [("k", "some"), ("x", x.toJson)]
  | .caseOption o n s => Json.mkObj [("k", "caseOption"), ("o", o.toJson), ("none", n.toJson), ("some", s.toJson)]
  | .ok e x => Json.mkObj [("k", "ok"), ("other", e.toJson), ("x", x.toJson)]
  | .err a x => Json.mkObj [("k", "err"), ("other", a.toJson), ("x", x.toJson)]
  | .caseResult r e a => Json.mkObj [("k", "caseResult"), ("r", r.toJson), ("error", e.toJson), ("ok", a.toJson)]
  | .nil a => Json.mkObj [("k", "nil"), ("type", a.toJson)]
  | .cons x xs => Json.mkObj [("k", "cons"), ("x", x.toJson), ("xs", xs.toJson)]
  | .foldl st i xs => Json.mkObj [("k", "foldl"), ("step", st.toJson), ("init", i.toJson), ("xs", xs.toJson)]
  | .wrap t x => Json.mkObj [("k", "wrap"), ("type", t.toJson), ("x", x.toJson)]
  | .unwrap x => Json.mkObj [("k", "unwrap"), ("x", x.toJson)]
  | .callRef n a => Json.mkObj [("k", "call"), ("name", n), ("arg", a.toJson)]

partial def UExpr.fromJson (j : Json) : Except String UExpr := do
  let k ← j.getObjValAs? String "k"
  let e (f : String) : Except String UExpr := do UExpr.fromJson (← j.getObjVal? f)
  let t (f : String) : Except String Ty := do Ty.fromJson (← j.getObjVal? f)
  match k with
  | "var" => pure (.var (← j.getObjValAs? Nat "i"))
  | "bool" => pure (.litBool (← j.getObjValAs? Bool "v"))
  | "nat" => pure (.litNat (← parseNatStr (← j.getObjValAs? String "v")))
  | "int" => pure (.litInt (← parseIntStr (← j.getObjValAs? String "v")))
  | "unit" => pure .unit
  | "enumLit" => pure (.enumLit (← t "type") (← j.getObjValAs? Nat "i"))
  | "enumEq" => pure (.enumEq (← e "a") (← e "b"))
  | "let" => pure (.let_ (← e "e") (← e "body"))
  | "if" => pure (.ite (← e "c") (← e "t") (← e "f"))
  | "bin" => pure (.bin (← j.getObjValAs? String "op") (← e "a") (← e "b"))
  | "un" => pure (.un (← j.getObjValAs? String "op") (← e "a"))
  | "pair" => pure (.pair (← e "a") (← e "b"))
  | "fst" => pure (.fst (← e "p"))
  | "snd" => pure (.snd (← e "p"))
  | "inl" => pure (.inl (← t "other") (← e "x"))
  | "inr" => pure (.inr (← t "other") (← e "x"))
  | "caseSum" => pure (.caseSum (← e "s") (← e "l") (← e "r"))
  | "none" => pure (.none (← t "type"))
  | "some" => pure (.some (← e "x"))
  | "caseOption" => pure (.caseOption (← e "o") (← e "none") (← e "some"))
  | "ok" => pure (.ok (← t "other") (← e "x"))
  | "err" => pure (.err (← t "other") (← e "x"))
  | "caseResult" => pure (.caseResult (← e "r") (← e "error") (← e "ok"))
  | "nil" => pure (.nil (← t "type"))
  | "cons" => pure (.cons (← e "x") (← e "xs"))
  | "foldl" => pure (.foldl (← e "step") (← e "init") (← e "xs"))
  | "wrap" => pure (.wrap (← t "type") (← e "x"))
  | "unwrap" => pure (.unwrap (← e "x"))
  | "call" => pure (.callRef (← j.getObjValAs? String "name") (← e "arg"))
  | other => throw s!"unknown IR node kind '{other}'"

def Def.erase (d : Def) : UDef :=
  { id := d.id, param := d.param, result := d.result, body := d.body.erase, export_ := d.export_, paramNames := d.paramNames }

/-- Enums must have pairwise distinct constructor names. -/
partial def Ty.wf : Ty → Except String Unit
  | .enum n cs => if cs.eraseDups.length == cs.length then pure () else throw s!"enum {n} has duplicate constructors"
  | .prod a b | .sum a b | .result a b => do a.wf; b.wf
  | .option a | .list a => a.wf
  | .named n fs t => do
    if fs.eraseDups.length != fs.length then throw s!"record {n} has duplicate fields"
    if (Ty.named n fs t).isVariant then
      -- #82: a variant: one alternative per constructor, each a record
      let some alts := t.alternatives fs.length | throw s!"variant {n} does not match its constructors"
      for a in alts do
        match a with
        | .named _ _ _ => if a.isVariant then throw s!"variant {n}: alternative is not a record" else a.wf
        | _ => throw s!"variant {n}: alternative is not a record"
    else
      let some cs := t.components fs.length | throw s!"record {n}: {fs.length} fields do not match {repr t}"
      for c in cs do c.wf
  | _ => pure ()

/-- Every type mentioned anywhere in an untyped expression. -/
partial def UExpr.types : UExpr → List Ty
  | .enumLit t _ | .none t => [t]
  | .inl t x | .inr t x | .ok t x | .err t x => t :: x.types
  | .nil a => [a]
  | .cons x xs => x.types ++ xs.types
  | .foldl st i xs => st.types ++ i.types ++ xs.types
  | .wrap t x => t :: x.types
  | .unwrap x => x.types
  | .callRef _ a => a.types
  | .enumEq a b | .let_ a b | .bin _ a b | .pair a b => a.types ++ b.types
  | .ite a b c | .caseSum a b c | .caseOption a b c | .caseResult a b c => a.types ++ b.types ++ c.types
  | .un _ a | .fst a | .snd a | .some a => a.types
  | _ => []

/-- Dot-separated, non-empty segments of ASCII letters, digits and `_`,
each starting with a letter. -/
def isStableId (s : String) : Bool :=
  let segs := s.splitOn "."
  !segs.isEmpty && segs.all fun seg => match seg.toList with
    | c :: cs => c.isAlpha && c.toNat < 128 && cs.all fun d => (d.isAlphanum || d == '_') && d.toNat < 128
    | [] => false

/-- Type-check one definition; `fns` are the definitions it may call
(earlier in the module, hence the call graph is acyclic). -/
def checkDefIn (fns : List Def) (d : UDef) : Except String Def := do
  unless isStableId d.id do throw s!"invalid stable id '{d.id}'"
  for t in d.param :: d.result :: d.body.types do t.wf
  let ⟨ρ, b⟩ ← checkIn fns [d.param] d.body |>.mapError (s!"{d.id}: " ++ ·)
  if h : ρ = d.result then
    pure { id := d.id, param := d.param, result := d.result, body := h ▸ b, export_ := d.export_, paramNames := d.paramNames }
  else throw s!"{d.id}: declared result {repr d.result} but body has type {repr ρ}"

def checkDef (d : UDef) : Except String Def := checkDefIn [] d

/-- Type-check a whole module in order: each definition may only call
definitions that precede it; ids must be unique. -/
def checkModule (ds : List UDef) : Except String (List Def) := do
  let mut out : Array Def := #[]
  for d in ds do
    if out.any (·.id == d.id) then throw s!"duplicate definition id '{d.id}'"
    out := out.push (← checkDefIn out.toList d)
  return out.toList

def moduleToJson (name : String) (defs : List UDef) : Json :=
  Json.mkObj [("irVersion", (irVersion : Json)), ("module", name),
    ("defs", Json.arr (defs.toArray.map fun d => Json.mkObj [
      ("id", d.id), ("export", d.export_), ("param", d.param.toJson), ("result", d.result.toJson),
      ("body", d.body.toJson)]))]

/-- Parse and re-type-check a serialised module. -/
def loadModule (j : Json) : Except String (String × List Def) := do
  let v ← j.getObjValAs? Nat "irVersion"
  unless v == irVersion do throw s!"unsupported irVersion {v}"
  let name ← j.getObjValAs? String "module"
  let ds ← j.getObjValAs? (Array Json) "defs"
  let mut us : Array UDef := #[]
  for dj in ds do
    us := us.push { id := ← dj.getObjValAs? String "id",
                    export_ := ← dj.getObjValAs? Bool "export",
                    param := ← Ty.fromJson (← dj.getObjVal? "param"),
                    result := ← Ty.fromJson (← dj.getObjVal? "result"),
                    body := ← UExpr.fromJson (← dj.getObjVal? "body") }
  return (name, ← checkModule us.toList)

end DomainC.IR
