import DomainC.IR.Json
import DomainC.Frontend.Lower
import DomainC.Verification.Elab
import DomainC.Verification.Audit
-- The generated validation source imports these; importing them here puts
-- their .olean files in the worker's build closure (#80).
import DomainC.Verified.ToIR
import DomainC.Verified.Compile
/-!
# Translation validation of lowering (D17, `ir_verified`)

The frontend's lowering is not proved correct in general. Instead, for every
lowered definition we generate — and have the Lean kernel check — the theorem

  `∀ x₁ … xₙ, irᵢ.eval (.cons (ToIR.conv (x₁, …, xₙ)) .nil) = ToIR.conv (f x₁ … xₙ)`

where `irᵢ` is the lowered IR as a typed term and `ToIR.conv` the
representation of Lean values as IR values (instances for the entry's enums
and structures are generated alongside). The proof is one generic tactic; if
it fails for any definition, `ir` stays `not_verified` (nothing is assumed).
-/
namespace DomainC.Verified
open Lean DomainC.IR

def lq (s : String) : String := "\"" ++ s ++ "\""

/-- A list of string literals without list-literal notation (`[a, b]` is a
syntax extension that is unavailable when the worker re-elaborates after
importing modules in-process). -/
def lstr (xs : List String) : String :=
  xs.foldr (fun x acc => s!"(List.cons {lq x} {acc})") "List.nil"

partial def tySrc : Ty → String
  | .bool => ".bool" | .unit => ".unit" | .nat => ".nat" | .int => ".int"
  | .enum n cs => s!"(.enum {lq n} {lstr cs})"
  | .prod a b => s!"(.prod {tySrc a} {tySrc b})"
  | .sum a b => s!"(.sum {tySrc a} {tySrc b})"
  | .option a => s!"(.option {tySrc a})"
  | .result e a => s!"(.result {tySrc e} {tySrc a})"
  | .named n fs t => s!"(.named {lq n} {lstr fs} {tySrc t})"
  | .list a => s!"(.list {tySrc a})"

def varSrc {Γ : Ctx} {τ : Ty} : Var Γ τ → String
  | .here => ".here"
  | .there x => s!"(.there {varSrc x})"

def binSrc {a b c : Ty} (o : BinOp a b c) : String := "." ++ (reprStr o).drop ("DomainC.IR.BinOp.".length)
def unSrc {a b : Ty} (o : UnOp a b) : String := "." ++ (reprStr o).drop ("DomainC.IR.UnOp.".length)

/-- Typed IR expression as Lean source (elaborated against its type). -/
partial def exprSrc {Γ : Ctx} {τ : Ty} : Expr Γ τ → String
  | .var x => s!"(.var {varSrc x})"
  | .litBool b => s!"(.litBool {b})"
  | .litNat n => s!"(.litNat {n})"
  | .litInt i => s!"(.litInt ({i}))"
  | .unit => ".unit"
  | .enumLit i => s!"(.enumLit ⟨{i.val}, by decide⟩)"
  | .enumEq a b => s!"(.enumEq {exprSrc a} {exprSrc b})"
  | .let_ e b => s!"(.let_ {exprSrc e} {exprSrc b})"
  | .ite c t f => s!"(.ite {exprSrc c} {exprSrc t} {exprSrc f})"
  | .bin o a b => s!"(.bin {binSrc o} {exprSrc a} {exprSrc b})"
  | .un o a => s!"(.un {unSrc o} {exprSrc a})"
  | .pair a b => s!"(.pair {exprSrc a} {exprSrc b})"
  | .fst p => s!"(.fst {exprSrc p})"
  | .snd p => s!"(.snd {exprSrc p})"
  | .inl b x => s!"(.inl {tySrc b} {exprSrc x})"
  | .inr a x => s!"(.inr {tySrc a} {exprSrc x})"
  | .caseSum s l r => s!"(.caseSum {exprSrc s} {exprSrc l} {exprSrc r})"
  | .none a => s!"(.none {tySrc a})"
  | .some x => s!"(.some {exprSrc x})"
  | .caseOption o n s => s!"(.caseOption {exprSrc o} {exprSrc n} {exprSrc s})"
  | .ok e x => s!"(.ok {tySrc e} {exprSrc x})"
  | .err a x => s!"(.err {tySrc a} {exprSrc x})"
  | .caseResult r e a => s!"(.caseResult {exprSrc r} {exprSrc e} {exprSrc a})"
  | .nil a => s!"(.nil {tySrc a})"
  | .cons x xs => s!"(.cons {exprSrc x} {exprSrc xs})"
  | .foldl st i xs => s!"(.foldl {exprSrc st} {exprSrc i} {exprSrc xs})"
  | @Expr.wrap _ n fs t x => s!"(.wrap (n := {lq n}) (fs := {lstr fs}) {exprSrc x})"
  | .unwrap x => s!"(.unwrap {exprSrc x})"
  | @Expr.call _ σ ρ name body arg =>
    s!"(.call {lq name} ({exprSrc body} : DomainC.IR.Expr [{tySrc σ}] {tySrc ρ}) {exprSrc arg})"

/-- User enums and records mentioned by a type (for generated instances). -/
partial def userTypes : Ty → List Ty
  | t@(.enum _ _) => [t]
  | t@(.named _ cs inner) =>
    if t.isVariant then
      -- #82: the per-constructor records are not Lean types; their fields are
      let leaves := (inner.alternatives cs.length).getD []
      t :: leaves.flatMap fun l => match l with
        | .named _ _ li => userTypes li
        | _ => []
    else t :: userTypes inner
  | .prod a b | .sum a b | .result a b => userTypes a ++ userTypes b
  | .option a | .list a => userTypes a
  | _ => []

def nestConv (xs : List String) : String :=
  match xs with
  | [] => "()"
  | [x] => x
  | _ => "(" ++ ", ".intercalate xs ++ ")"  -- Lean tuples are right-nested

def instanceSrc (k : Nat) : Ty → String
  | t@(.enum n cs) =>
    let arms := (List.range cs.length).zip cs |>.map fun (i, c) => s!"    | @{n}.{c} => ⟨{i}, by decide⟩"
    let lemmas := (List.range cs.length).zip cs |>.map fun (i, c) =>
      s!"@[simp] theorem inst_{k}_c{i} : (DomainC.Verified.ToIR.conv @{n}.{c} : DomainC.IR.Ty.denote {tySrc t}) = ⟨{i}, by decide⟩ := rfl\n" ++
      s!"@[simp] theorem inst_{k}_eq{i} (x : @{n}) : ((DomainC.Verified.ToIR.conv x : DomainC.IR.Ty.denote {tySrc t}) = ⟨{i}, by decide⟩) ↔ x = @{n}.{c} := by\n  cases x <;> decide\n" ++
      s!"@[simp] theorem inst_{k}_eqn{i} (x : @{n}) : ((DomainC.Verified.ToIR.conv x : Fin {cs.length}) = ({i} : Fin {cs.length})) ↔ x = @{n}.{c} := by\n  cases x <;> decide"
    s!"instance inst_{k} : DomainC.Verified.ToIR @{n} {tySrc t} where\n  conv\n" ++ "\n".intercalate arms ++ "\n" ++ "\n".intercalate lemmas
  | t@(.named n cs inner) =>
    if t.isVariant then
      -- #82: constructor ↦ injection into the nested sum of field tuples
      let leaves := (inner.alternatives cs.length).getD []
      let nAlt := leaves.length
      let inj (i : Nat) (v : String) : String :=
        let core := if i + 1 == nAlt then v else s!"Sum.inl ({v})"
        (List.range (min i (nAlt - 1))).foldl (fun acc _ => s!"Sum.inr ({acc})") core
      let fieldTys (l : Ty) : List Ty := match l with
        | .named _ fs li => (li.components fs.length).getD []
        | _ => []
      let arms := ((List.range nAlt).zip (cs.zip leaves)).map fun (i, (c, l)) =>
        let ftys := fieldTys l
        let xs := (List.range ftys.length).map (s!"f{·}")
        let pat := if xs.isEmpty then s!"@{n}.{c}" else s!"@{n}.{c} {" ".intercalate xs}"
        -- ascribe each field's IR type: instance search is keyed on it
        let val := nestConv ((xs.zip ftys).map fun ((x : String), (ft : Ty)) => s!"(DomainC.Verified.ToIR.conv {x} : DomainC.IR.Ty.denote {tySrc ft})")
        (pat, inj i (if xs.isEmpty then "()" else val), xs)
      let lemmas := ((List.range nAlt).zip arms).map fun (i, (pat, val, xs)) =>
        let q := if xs.isEmpty then "" else s!"∀ {" ".intercalate xs}, "
        s!"@[simp] theorem inst_{k}_v{i} : {q}(DomainC.Verified.ToIR.conv ({pat}) : DomainC.IR.Ty.denote {tySrc t}) = {val} := by
  {if xs.isEmpty then "rfl" else "intros; rfl"}"
      s!"instance inst_{k} : DomainC.Verified.ToIR @{n} {tySrc t} where
  conv
" ++
        "
".intercalate (arms.map fun (pat, val, _) => s!"    | {pat} => {val}") ++ "
" ++ "
".intercalate lemmas
    else
    let fs := cs
    let body := nestConv (fs.map fun f => s!"DomainC.Verified.ToIR.conv a.{f}")
    s!"instance inst_{k} : DomainC.Verified.ToIR @{n} {tySrc t} where\n  conv a := {body}\n" ++
    s!"@[simp] theorem inst_{k}_s (a : @{n}) : (DomainC.Verified.ToIR.conv a : DomainC.IR.Ty.denote {tySrc t}) = {body} := rfl"
  | _ => ""

/-- Tactics splitting a parameter of record type into its fields and
case-splitting enum fields (so IR enum indices meet Lean constructors).
Each tactic must run on *every* goal (#92): a preceding `cases` multiplies
the goals, so callers wrap each one in `all_goals`, never chain with `;`. -/
partial def destructure (v : String) (t : Ty) (k : Nat) : List String :=
  if t.isVariant then  -- #82: split by constructor, naming the fields
    match t with
    | .named _ cs inner =>
      let leaves := (inner.alternatives cs.length).getD []
      let fieldTys (l : Ty) : List Ty := match l with
        | .named _ fs li => (li.components fs.length).getD []
        | _ => []
      let pats := ((List.range leaves.length).zip leaves).map fun (i, l) =>
        let names := (List.range (fieldTys l).length).map fun j => s!"{v}_{k}_{i}_{j}"
        "⟨" ++ ", ".intercalate names ++ "⟩"
      let enumCases := ((List.range leaves.length).zip leaves).flatMap fun (i, l) =>
        ((List.range (fieldTys l).length).zip (fieldTys l)).filterMap fun (j, ft) => match ft with
          | .enum _ _ => some s!"try cases {v}_{k}_{i}_{j}"
          | _ => none
      [s!"rcases {v} with {" | ".intercalate pats}"] ++ enumCases
    | _ => []
  else
  match t with
  | .named _ fs inner =>
    match inner.components fs.length with
    | some cs =>
      let ys := (List.range cs.length).map fun j => s!"{v}_{k}_{j}"
      let cases := (ys.zip cs).filterMap fun (y, c) => match c with
        | .enum _ _ => some s!"cases {y}"
        | _ => none
      let obt := if ys.length == 1 then [] else [s!"obtain ⟨{", ".intercalate ys}⟩ := {v}"]
      obt ++ cases
    | none => []
  | .enum _ _ => [s!"cases {v}"]
  -- #110: split an `Option` parameter, then its payload (in the `some` goal)
  | .option inner =>
    [s!"rcases {v} with _ | {v}_o"] ++ (destructure s!"{v}_o" inner k).map (s!"try " ++ ·)
  | _ => []

/-- Run each tactic on all goals, in order. -/
def onAllGoals (tacs : List String) : List String := tacs.map fun t => s!"all_goals ({t})"

/-- Generate the validation file for an entry. -/
def validationSource (module : Name) (defs : List Def) (sigs : List Frontend.LeanSig) : String :=
  let found := (defs.flatMap fun d => userTypes d.param ++ userTypes d.result).eraseDups
  -- dependencies first: enums, then records innermost-first
  let isEnum : Ty → Bool := fun | .enum _ _ => true | _ => false
  let tys := found.filter isEnum ++ (found.filter (!isEnum ·)).reverse
  let insts := (List.range tys.length).zip tys |>.map fun (k, t) => instanceSrc k t
  let unfold := ", ".intercalate (sigs.map fun s => s.decl.toString)
  let thms := (List.range defs.length).zip defs |>.filterMap fun (i, d) => do
    let sig ← sigs.find? (·.id == d.id)
    let xs := (List.range sig.params.length).map (s!"x{·}")
    let binders := " ".intercalate ((xs.zip sig.params).map fun (x, t) => s!"({x} : {t})")
    let arg := if xs.isEmpty then "()" else nestConv xs
    let conv := s!"(DomainC.Verified.ToIR.conv {arg})"
    let envS := if xs.isEmpty then "(DomainC.IR.Env.cons (τ := .unit) () .nil)" else s!"(.cons {conv} .nil)"
    let app := if xs.isEmpty then s!"@{sig.decl}" else s!"(@{sig.decl} {" ".intercalate xs})"
    let quant := if xs.isEmpty then "" else s!"∀ {binders}, "
    let part1 := s!"def ir_{i} : DomainC.IR.Expr [{tySrc d.param}] {tySrc d.result} :=\n  {exprSrc d.body}\n\n"
    let part2 := s!"theorem tv_{i} : {quant}(ir_{i}).eval {envS} = DomainC.Verified.ToIR.conv {app} := by\n"
    let argTys : List Ty := match d.param.components xs.length with
      | some cs => if xs.isEmpty then [] else cs
      | none => []
    let introS := if xs.isEmpty then "" else s!"  intro {" ".intercalate xs}\n"
    -- #95: split records first, unfold once, then case-split enum fields one
    -- at a time, simplifying after each split so that branches are pruned
    -- before the next split (instead of simplifying the full product of cases).
    let tacs := ((xs.zip argTys).zip (List.range xs.length)).flatMap fun ((x, t), k) => destructure x t k
    let obtains := tacs.filter (·.startsWith "obtain")
    let splits := tacs.filter (!·.startsWith "obtain")
    -- folds over lists: element and accumulator split like the parameters
    let elemTy := argTys.findSome? fun t => match t with | .list e => some e | _ => none
    -- With a fold, a `simp` between splits would normalise the fold's step
    -- function out of the shape `foldl_conv'` expects: split first there.
    let progressive := elemTy.isNone
    let simpS := s!"DomainC.IR.Expr.eval, DomainC.IR.Env.get, DomainC.IR.BinOp.eval, DomainC.IR.UnOp.eval, ir_{i}, {unfold}"
    let unfoldS := s!"  all_goals (simp only [{simpS}, DomainC.Verified.conv_ite]; try simp only [List.foldl_map, List.map_id_fun, id_eq])\n"
    let part3 :=
      if progressive then
        let destrS := String.join ((onAllGoals obtains).map fun t => s!"  {t}\n")
        let splitS := String.join (splits.map fun t => s!"  all_goals ({t}) <;> (try simp)\n")
        introS ++ destrS ++ unfoldS ++ splitS
      else
        introS ++ String.join ((onAllGoals (obtains ++ splits)).map fun t => s!"  {t}\n") ++ unfoldS
    let foldStep := match elemTy with
      | some et =>
        let dd := "; ".intercalate (onAllGoals (destructure "fa" d.result 90 ++ destructure "fe" et 91))
        let dd := if dd == "" then "skip" else dd
        s!"  all_goals try (apply DomainC.Verified.foldl_conv' <;> first | (intro fa fe; {dd}; all_goals (simp [{simpS}] <;> try ((repeat' split) <;> simp_all <;> try omega))) | simp [{simpS}])\n"
      | none => ""
    -- #110: a `match` on an `if` (e.g. a lookup returning `Option`): split both
    -- matches, then the `if`s in the resulting equations, so both sides are
    -- resolved by the same conditions (all or nothing: otherwise unchanged)
    -- #111: folds produced by desugaring list operations become the library
    -- functions again before the generic simplification. `dsimp` first: it
    -- also reduces environment lookups inside `Decidable` instances, which
    -- `simp` leaves alone and which would otherwise mention the accumulator.
    let desugarS := ", ".intercalate (["foldl_cons_map", "foldl_cons_filter", "foldl_or_any", "foldl_and_all", "foldl_find_rev",
      "foldl_cons_filter_prop", "foldl_cons_filter_not", "foldl_find_rev_prop", "foldr_find", "foldr_find_prop"].flatMap fun l => [s!"DomainC.Verified.{l}", s!"DomainC.Verified.{l}_ir"]) ++
      ", List.map_reverse, List.reverse_reverse, List.map_map, List.filter_map, List.any_map, List.all_map, List.find?_map, Function.comp_def, Option.or_none, DomainC.Verified.conv_option_map"
    let part4 := foldStep ++ s!"  all_goals try dsimp only [{simpS}]\n  all_goals try simp only [{desugarS}]\n  all_goals try simp [{desugarS}]\n  all_goals try ((intros; (repeat' split) <;> simp_all <;> try omega); done)\n  all_goals first | done | (split <;> split <;> (repeat' (first | (split at *) | done)) <;> (try simp_all) <;> (try subst_vars) <;> (try simp_all) <;> (try (rename_i e; subst e)) <;> simp_all <;> try omega; done) | (split <;> (repeat' (first | (split at *) | done)) <;> (try simp_all) <;> (try subst_vars) <;> (try simp_all) <;> (try (rename_i e; subst e)) <;> simp_all <;> try omega; done) | skip\n  all_goals try ((repeat' split) <;> simp_all <;> try omega)\n\n"
    -- composition with the verified backend: Lean definition ↦ JExpr semantics
    let part5 := s!"theorem e2e_{i} : {quant}DomainC.Verified.evalJ (DomainC.Verified.encEnv {envS}) (DomainC.Verified.compile (ir_{i})) = some (DomainC.Verified.encode _ (DomainC.Verified.ToIR.conv {app})) := by\n"
    let part6 := s!"  intros\n  rw [← tv_{i}]\n  exact DomainC.Verified.compile_correct _ _ (by decide)\n"
    pure (part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6)
  s!"import {module}\nimport DomainC.Verified.ToIR\nimport DomainC.Verified.Compile\n\nset_option maxHeartbeats 2000000\nset_option linter.unusedSimpArgs false\n\n" ++
    "\n\n".intercalate insts ++ "\n\n" ++ "\n".intercalate thms

/-- Elaborate the validation file; every `tv_i` must exist, be error-free and
pass the axiom audit. Returns (all validated?, messages). -/
def validateLowering (module : Name) (defs : List Def) (sigs : List Frontend.LeanSig) :
    IO (Bool × List String) := do
  let src := validationSource module defs sigs
  let r ← Verification.elabString src "<ir-validation>" `DomainC.IRValidation
  let mut msgs : List String := []
  for m in r.messages do
    if m.severity == .error then msgs := msgs ++ [(← m.toString).trimRight]
  let mut ok := msgs.isEmpty
  for i in List.range defs.length do
    for pre in ["tv_", "e2e_"] do
      let n := Name.mkSimple s!"{pre}{i}"
      match Verification.auditConst r.env n with
      | .ok _ => pure ()
      | .missing => ok := false; msgs := msgs ++ [s!"{pre}{i} missing"]
      | .rejected _ bad => ok := false; msgs := msgs ++ [s!"{pre}{i} uses {bad.toList}"]
  return (ok, msgs)

end DomainC.Verified
