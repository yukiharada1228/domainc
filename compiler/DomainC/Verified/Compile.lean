import DomainC.Verified.JS
import DomainC.IR.Untyped
/-!
# Verified compilation IR → JExpr (D16)

`compile_correct`: for every IR expression whose enum comparisons are on
types with distinct constructor names (`enumsWf`, guaranteed by
`IR.checkDef`'s well-formedness check), evaluating the compiled `JExpr` in
the encoded environment gives exactly the encoding of the IR result.
-/
namespace DomainC.Verified
open DomainC.IR

def binJ {a b c : Ty} : BinOp a b c → JOp2
  | .natAdd | .intAdd => .add
  | .natSub => .natSub
  | .intSub => .sub
  | .natMul | .intMul => .mul
  | .natDiv => .natDiv
  | .natMod => .natMod
  | .natEq | .intEq | .boolEq => .eqv
  | .natLt | .intLt => .lt
  | .natLe | .intLe => .le
  | .and => .and
  | .or => .or

def unJ {a b : Ty} : UnOp a b → JOp1
  | .not => .not
  | .intNeg => .neg
  | .natToInt => .toInt

/-- TypeScript type of the verified backend's runtime representation
(records are their underlying tuples; Nat is `bigint`). Printing only. -/
partial def tsTy : Ty → String
  | .bool => "boolean"
  | .unit => "null"
  | .nat | .int => "bigint"
  | .enum _ cs => if cs.isEmpty then "never" else " | ".intercalate (cs.map fun c => "\"" ++ c ++ "\"")
  | .prod a b => s!"readonly [{tsTy a}, {tsTy b}]"
  | .sum a b => s!"\{ readonly _tag: \"Inl\"; readonly value: {tsTy a} } | \{ readonly _tag: \"Inr\"; readonly value: {tsTy b} }"
  | .option a => s!"\{ readonly _tag: \"None\" } | \{ readonly _tag: \"Some\"; readonly value: {tsTy a} }"
  | .result e a => s!"\{ readonly _tag: \"Ok\"; readonly value: {tsTy a} } | \{ readonly _tag: \"Error\"; readonly error: {tsTy e} }"
  | .named _ _ t => tsTy t
  | .list a => s!"ReadonlyArray<{tsTy a}>"

def compile {Γ : Ctx} {τ : Ty} : Expr Γ τ → JExpr
  | .var x => .var x.toNat
  | .litBool b => .bool b
  | .litNat n => .big n
  | .litInt i => .big i
  | .unit => .null
  | @Expr.enumLit _ _ cs i => .str (cs[i.val]'i.isLt)
  | .enumEq a b => .op2 .eqv (compile a) (compile b)
  | @Expr.let_ _ σ τ e b => .letE (tsTy σ) (tsTy τ) (compile e) (compile b)
  | .ite c t f => .cond (compile c) (compile t) (compile f)
  | .bin op a b => .op2 (binJ op) (compile a) (compile b)
  | .un op a => .op1 (unJ op) (compile a)
  | .pair a b => .pair (compile a) (compile b)
  | .fst p => .idx (compile p) 0
  | .snd p => .idx (compile p) 1
  | .inl _ x => .tagged "Inl" "value" (compile x)
  | .inr _ x => .tagged "Inr" "value" (compile x)
  | @Expr.caseSum _ a b τ s l r => .caseTag (compile s) "Inl" (some "value") (compile l) (some "value") (compile r) (tsTy (.sum a b)) (tsTy a) (tsTy b) (tsTy τ)
  | .none _ => .tag0 "None"
  | .some x => .tagged "Some" "value" (compile x)
  | @Expr.caseOption _ a τ o n s => .caseTag (compile o) "None" none (compile n) (some "value") (compile s) (tsTy (.option a)) "never" (tsTy a) (tsTy τ)
  | .ok _ x => .tagged "Ok" "value" (compile x)
  | .err _ x => .tagged "Error" "error" (compile x)
  | @Expr.caseResult _ te ta τ r e a => .caseTag (compile r) "Ok" (some "value") (compile a) (some "error") (compile e) (tsTy (.result te ta)) (tsTy ta) (tsTy te) (tsTy τ)
  | .nil _ => .nil
  | .cons x xs => .cons (compile x) (compile xs)
  | @Expr.foldl _ a b step init xs => .foldl (tsTy a) (tsTy b) (compile step) (compile init) (compile xs)
  | .wrap x => compile x
  | .unwrap x => compile x
  | @Expr.call _ σ ρ name body arg => .call name (tsTy σ) (tsTy ρ) (compile body) (compile arg)

/-- Enum comparisons only on types with pairwise distinct constructor names. -/
def enumsWf {Γ : Ctx} {τ : Ty} : Expr Γ τ → Bool
  | @Expr.enumEq _ _ cs a b => decide cs.Nodup && enumsWf a && enumsWf b
  | .let_ e b => enumsWf e && enumsWf b
  | .ite c t f => enumsWf c && enumsWf t && enumsWf f
  | .bin _ a b => enumsWf a && enumsWf b
  | .un _ a => enumsWf a
  | .pair a b => enumsWf a && enumsWf b
  | .fst p | .snd p => enumsWf p
  | .inl _ x | .inr _ x | .some x | .ok _ x | .err _ x | .wrap x | .unwrap x => enumsWf x
  | .caseSum s l r => enumsWf s && enumsWf l && enumsWf r
  | .caseOption o n s => enumsWf o && enumsWf n && enumsWf s
  | .caseResult r e a => enumsWf r && enumsWf e && enumsWf a
  | .call _ body arg => enumsWf body && enumsWf arg
  | .cons x xs => enumsWf x && enumsWf xs
  | .foldl step init xs => enumsWf step && enumsWf init && enumsWf xs
  | _ => true

theorem encEnv_get {Γ : Ctx} {τ : Ty} (ρ : Env Γ) (x : Var Γ τ) :
    (encEnv ρ)[x.toNat]? = some (encode τ (ρ.get x)) := by
  induction x with
  | here => cases ρ; rfl
  | there x ih => cases ρ with
    | cons v ρ' => simp [encEnv, Var.toNat, Env.get, ih]

theorem nodup_getElem_inj : ∀ {cs : List String} (_ : cs.Nodup) {i j : Nat}
    (hi : i < cs.length) (hj : j < cs.length), cs[i] = cs[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (by simp)
  | c :: cs, h, i, j, hi, hj, e => by
    rw [List.nodup_cons] at h
    cases i with
    | zero => cases j with
      | zero => rfl
      | succ j =>
        simp at e; exfalso; apply h.1; rw [e]; exact List.getElem_mem _
    | succ i => cases j with
      | zero =>
        simp at e; exfalso; apply h.1; rw [← e]; exact List.getElem_mem _
      | succ j =>
        simp at e; congr 1
        exact nodup_getElem_inj h.2 (by simp at hi; omega) (by simp at hj; omega) e

theorem nodup_get_eq {cs : List String} (h : cs.Nodup) (i j : Fin cs.length) :
    (cs[i.val] = cs[j.val]) ↔ i = j := by
  constructor
  · intro hij
    exact Fin.ext (nodup_getElem_inj h i.isLt j.isLt hij)
  · intro hij; rw [hij]

theorem binJ_correct {a b c : Ty} (op : BinOp a b c) (x : a.denote) (y : b.denote) :
    evalOp2 (binJ op) (encode a x) (encode b y) = some (encode c (op.eval x y)) := by
  cases op
  case natDiv =>
    by_cases h : y = 0
    · subst h; simp [binJ, evalOp2, encode, BinOp.eval]
    · have h' : (y : Int) ≠ 0 := by exact_mod_cast h
      simp only [binJ, evalOp2, encode, BinOp.eval, h', if_false, Int.ofNat_tdiv]
  case natMod =>
    by_cases h : y = 0
    · subst h; simp [binJ, evalOp2, encode, BinOp.eval]
    · have h' : (y : Int) ≠ 0 := by exact_mod_cast h
      simp only [binJ, evalOp2, encode, BinOp.eval, h', if_false, Int.ofNat_tmod]
  all_goals simp [binJ, evalOp2, encode, BinOp.eval]
  all_goals first
    | exact Int.ofNat_inj
    | omega
    | (constructor <;> intro h <;> omega)
    | (split <;> omega)
    | skip

theorem unJ_correct {a b : Ty} (op : UnOp a b) (x : a.denote) :
    evalOp1 (unJ op) (encode a x) = some (encode b (op.eval x)) := by
  cases op <;> rfl

theorem encEnv_cons {Γ : Ctx} {σ : Ty} (v : σ.denote) (ρ : Env Γ) :
    encode σ v :: encEnv ρ = encEnv (Env.cons v ρ) := rfl

/-- The compiled fold over the encoded list computes the encoded fold. -/
theorem foldlM_encode {Γ : Ctx} {a b : Ty} (step : Expr (a :: b :: Γ) b) (ρ : Env Γ)
    (hstep : ∀ ρ' : Env (a :: b :: Γ), evalJ (encEnv ρ') (compile step) = some (encode b (step.eval ρ')))
    (xs : List a.denote) (acc : b.denote) :
    (xs.map (encode a)).foldlM (fun acc' v => evalJ (v :: acc' :: encEnv ρ) (compile step)) (encode b acc) =
      some (encode b (xs.foldl (fun acc x => step.eval (.cons x (.cons acc ρ))) acc)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldlM_cons, List.foldl_cons]
    have h := hstep (.cons x (.cons acc ρ))
    simp only [encEnv] at h
    rw [h]
    exact ih _

/-- **Semantic preservation of the backend** (kernel-checked): compiled code
evaluates to the encoding of the IR evaluator's result. -/
theorem compile_correct {Γ : Ctx} {τ : Ty} (e : Expr Γ τ) :
    ∀ (ρ : Env Γ), enumsWf e = true →
      evalJ (encEnv ρ) (compile e) = some (encode τ (e.eval ρ)) := by
  induction e with
  | var x => intro ρ _; simp [compile, evalJ, Expr.eval, encEnv_get]
  | litBool b => intro _ _; rfl
  | litNat n => intro _ _; rfl
  | litInt i => intro _ _; rfl
  | unit => intro _ _; rfl
  | enumLit i => intro _ _; rfl
  | enumEq a b iha ihb =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [compile, evalJ, iha ρ h.1.2, ihb ρ h.2, Expr.eval, encode, evalOp2, Option.bind_eq_bind, Option.bind_some]
    congr 2
    exact decide_eq_decide.mpr (nodup_get_eq h.1.1 _ _)
  | let_ e b ihe ihb =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp only [compile, evalJ, ihe ρ h.1, Expr.eval, Option.bind_eq_bind, Option.bind_some, encEnv_cons]
    exact ihb _ h.2
  | ite c t f ihc iht ihf =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp only [compile, evalJ, ihc ρ h.1.1, Expr.eval, encode, Option.bind_eq_bind, Option.bind_some]
    cases hc : c.eval ρ with
    | true => simp [iht ρ h.1.2]
    | false => simp [ihf ρ h.2]
  | bin op a b iha ihb =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp only [compile, evalJ, iha ρ h.1, ihb ρ h.2, Expr.eval, Option.bind_eq_bind, Option.bind_some, binJ_correct]
  | un op a iha =>
    intro ρ h
    simp only [enumsWf] at h
    simp only [compile, evalJ, iha ρ h, Expr.eval, Option.bind_eq_bind, Option.bind_some, unJ_correct]
  | pair a b iha ihb =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp [compile, evalJ, iha ρ h.1, ihb ρ h.2, Expr.eval, encode]
  | fst p ih =>
    intro ρ h
    simp only [enumsWf] at h
    simp only [compile, evalJ, ih ρ h, Expr.eval, Option.bind_eq_bind, Option.bind_some]
    cases hp : p.eval ρ
    simp [encode]
  | snd p ih =>
    intro ρ h
    simp only [enumsWf] at h
    simp only [compile, evalJ, ih ρ h, Expr.eval, Option.bind_eq_bind, Option.bind_some]
    cases hp : p.eval ρ
    simp [encode]
  | inl b x ih => intro ρ h; simp [compile, evalJ, ih ρ h, Expr.eval, encode, enumsWf] at *
  | inr a x ih => intro ρ h; simp [compile, evalJ, ih ρ h, Expr.eval, encode, enumsWf] at *
  | none a => intro _ _; rfl
  | some x ih => intro ρ h; simp [compile, evalJ, ih ρ h, Expr.eval, encode, enumsWf] at *
  | ok e x ih => intro ρ h; simp [compile, evalJ, ih ρ h, Expr.eval, encode, enumsWf] at *
  | err a x ih => intro ρ h; simp [compile, evalJ, ih ρ h, Expr.eval, encode, enumsWf] at *
  | caseSum s l r ihs ihl ihr =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp only [compile, evalJ, ihs ρ h.1.1, Expr.eval, Option.bind_eq_bind, Option.bind_some]
    cases hv : s.eval ρ with
    | inl x =>
      simp [encode, lookupField, bindField, encEnv_cons, ihl (.cons x ρ) h.1.2]
    | inr y =>
      simp [encode, lookupField, bindField, encEnv_cons, ihr (.cons y ρ) h.2]
  | caseOption o n s iho ihn ihs =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp only [compile, evalJ, iho ρ h.1.1, Expr.eval, Option.bind_eq_bind, Option.bind_some]
    cases hv : o.eval ρ with
    | none => simp [encode, lookupField, bindField, ihn ρ h.1.2]
    | some x => simp [encode, lookupField, bindField, encEnv_cons, ihs (.cons x ρ) h.2]
  | caseResult r e a ihr ihe iha =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp only [compile, evalJ, ihr ρ h.1.1, Expr.eval, Option.bind_eq_bind, Option.bind_some]
    cases hv : r.eval ρ with
    | ok x => simp [encode, lookupField, bindField, encEnv_cons, iha (.cons x ρ) h.2]
    | error x => simp [encode, lookupField, bindField, encEnv_cons, ihe (.cons x ρ) h.1.2]
  | nil a => intro _ _; rfl
  | cons x xs ihx ihxs =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp [compile, evalJ, ihx ρ h.1, ihxs ρ h.2, Expr.eval, encode]
  | foldl step init xs ihs ihi ihxs =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp only [compile, evalJ, ihi ρ h.1.2, ihxs ρ h.2, Expr.eval, encode, Option.bind_eq_bind, Option.bind_some]
    exact foldlM_encode step ρ (fun ρ' => ihs ρ' h.1.1) _ _
  | wrap x ih => intro ρ h; simp only [enumsWf] at h; simpa [compile, Expr.eval, encode] using ih ρ h
  | unwrap x ih => intro ρ h; simp only [enumsWf] at h; simpa [compile, Expr.eval, encode] using ih ρ h
  | call name body arg ihb iha =>
    intro ρ h
    simp only [enumsWf, Bool.and_eq_true] at h
    simp only [compile, evalJ, iha ρ h.2, Expr.eval, Option.bind_eq_bind, Option.bind_some]
    have := ihb (.cons (arg.eval ρ) .nil) h.1
    simpa [encEnv] using this

end DomainC.Verified
