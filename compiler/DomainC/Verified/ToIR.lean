import DomainC.IR.Expr
import DomainC.Verified.ListDesugar
/-!
# Lean values ↦ IR values (for translation validation of lowering, D17)

`ToIR α τ` says how a Lean type `α` is represented by the IR type `τ`. Base
and structural instances live here; instances for user enums and
structures are generated together with the validation theorems.
-/
namespace DomainC.Verified
open DomainC.IR

class ToIR (α : Type) (τ : outParam Ty) where
  conv : α → τ.denote

instance : ToIR Nat .nat := ⟨id⟩
instance : ToIR Int .int := ⟨id⟩
instance : ToIR Bool .bool := ⟨id⟩
instance : ToIR Unit .unit := ⟨id⟩
instance {α β : Type} {a b : Ty} [ToIR α a] [ToIR β b] : ToIR (α × β) (.prod a b) :=
  ⟨fun (x, y) => (ToIR.conv x, ToIR.conv y)⟩
instance {α β : Type} {a b : Ty} [ToIR α a] [ToIR β b] : ToIR (α ⊕ β) (.sum a b) :=
  ⟨fun | .inl x => .inl (ToIR.conv x) | .inr y => .inr (ToIR.conv y)⟩
instance {α : Type} {a : Ty} [ToIR α a] : ToIR (Option α) (.option a) :=
  ⟨fun | .none => .none | .some x => .some (ToIR.conv x)⟩
instance {ε α : Type} {e a : Ty} [ToIR ε e] [ToIR α a] : ToIR (Except ε α) (.result e a) :=
  ⟨fun | .ok x => .ok (ToIR.conv x) | .error x => .error (ToIR.conv x)⟩

instance {α : Type} {a : Ty} [ToIR α a] : ToIR (List α) (.list a) := ⟨List.map ToIR.conv⟩

@[simp] theorem conv_list {α : Type} {a : Ty} [ToIR α a] (xs : List α) :
    (ToIR.conv xs : (Ty.list a).denote) = xs.map ToIR.conv := rfl

/-- On base types the representation is the identity (lets `simp` remove
`List.map ToIR.conv` over numbers and booleans). -/
@[simp] theorem conv_nat_eq_id : (ToIR.conv : Nat → Ty.nat.denote) = id := rfl
@[simp] theorem conv_int_eq_id : (ToIR.conv : Int → Ty.int.denote) = id := rfl
@[simp] theorem conv_bool_eq_id : (ToIR.conv : Bool → Ty.bool.denote) = id := rfl

@[simp] theorem conv_nat (n : Nat) : (ToIR.conv n : Ty.nat.denote) = n := rfl
@[simp] theorem conv_int (i : Int) : (ToIR.conv i : Ty.int.denote) = i := rfl
@[simp] theorem conv_bool (b : Bool) : (ToIR.conv b : Ty.bool.denote) = b := rfl
@[simp] theorem conv_prod {α β : Type} {a b : Ty} [ToIR α a] [ToIR β b] (x : α) (y : β) :
    (ToIR.conv (x, y) : (Ty.prod a b).denote) = (ToIR.conv x, ToIR.conv y) := rfl
@[simp] theorem conv_ok {ε α : Type} {e a : Ty} [ToIR ε e] [ToIR α a] (x : α) :
    (ToIR.conv (Except.ok x : Except ε α) : (Ty.result e a).denote) = .ok (ToIR.conv x) := rfl
@[simp] theorem conv_error {ε α : Type} {e a : Ty} [ToIR ε e] [ToIR α a] (x : ε) :
    (ToIR.conv (Except.error x : Except ε α) : (Ty.result e a).denote) = .error (ToIR.conv x) := rfl
@[simp] theorem conv_none {α : Type} {a : Ty} [ToIR α a] :
    (ToIR.conv (Option.none : Option α) : (Ty.option a).denote) = .none := rfl
@[simp] theorem conv_some {α : Type} {a : Ty} [ToIR α a] (x : α) :
    (ToIR.conv (Option.some x) : (Ty.option a).denote) = .some (ToIR.conv x) := rfl
@[simp] theorem conv_inl {α β : Type} {a b : Ty} [ToIR α a] [ToIR β b] (x : α) :
    (ToIR.conv (Sum.inl x : α ⊕ β) : (Ty.sum a b).denote) = .inl (ToIR.conv x) := rfl
@[simp] theorem conv_inr {α β : Type} {a b : Ty} [ToIR α a] [ToIR β b] (y : β) :
    (ToIR.conv (Sum.inr y : α ⊕ β) : (Ty.sum a b).denote) = .inr (ToIR.conv y) := rfl

/-- A fold commutes with the representation when its step does (used by
translation validation for folds over records). -/
theorem foldl_conv {α β : Type} {a b : Ty} [ToIR α a] [ToIR β b] (g : α → β → α)
    (f : a.denote → b.denote → a.denote) (init : α) (xs : List β)
    (h : ∀ x y, f (ToIR.conv x) (ToIR.conv y) = ToIR.conv (g x y)) :
    List.foldl f (ToIR.conv init) (xs.map ToIR.conv) = ToIR.conv (List.foldl g init xs) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons]; rw [h]; exact ih _

/-- `foldl_conv` with the initial IR value given up to equality (it is
usually already evaluated). -/
theorem foldl_conv' {α β : Type} {a b : Ty} [ToIR α a] [ToIR β b] (g : α → β → α)
    (f : a.denote → b.denote → a.denote) (v : a.denote) (init : α) (xs : List β)
    (hv : v = ToIR.conv init) (h : ∀ x y, f (ToIR.conv x) (ToIR.conv y) = ToIR.conv (g x y)) :
    List.foldl f v (xs.map ToIR.conv) = ToIR.conv (List.foldl g init xs) := by
  subst hv; exact foldl_conv g f init xs h

/-- Push `ToIR.conv` into an `if`. -/
theorem conv_ite {α : Type} {τ : Ty} [ToIR α τ] (c : Prop) [Decidable c] (x y : α) :
    (ToIR.conv (if c then x else y) : τ.denote) = if c then ToIR.conv x else ToIR.conv y := by
  split <;> rfl

/-! #111: `ListDesugar` lemmas with the accumulator at its IR type. `simp`
and `rw` match binder types up to reducible unfolding only, and
`Ty.denote` is not reducible, so each fold lemma is restated with the
accumulator types that `Expr.eval` produces. -/
section
variable {α : Type} {a : Ty}

theorem foldl_or_any_ir (p : α → Bool) (b : Ty.bool.denote) (l : List α) :
    List.foldl (fun (acc : Ty.bool.denote) x => acc || p x) b l = (b || l.any p) := foldl_or_any p b l

theorem foldl_and_all_ir (p : α → Bool) (b : Ty.bool.denote) (l : List α) :
    List.foldl (fun (acc : Ty.bool.denote) x => acc && p x) b l = (b && l.all p) := foldl_and_all p b l

theorem foldl_cons_map_ir (f : α → a.denote) (init : (Ty.list a).denote) (l : List α) :
    List.foldl (fun (acc : (Ty.list a).denote) x => f x :: acc) init l = (l.map f).reverse ++ init :=
  foldl_cons_map f init l

theorem foldl_cons_filter_ir (p : a.denote → Bool) (init : (Ty.list a).denote) (l : List a.denote) :
    List.foldl (fun (acc : (Ty.list a).denote) x => if p x = true then x :: acc else acc) init l =
      (l.filter p).reverse ++ init := foldl_cons_filter p init l

theorem foldl_cons_filter_prop_ir (P : a.denote → Prop) [DecidablePred P] (init : (Ty.list a).denote) (l : List a.denote) :
    List.foldl (fun (acc : (Ty.list a).denote) x => if P x then x :: acc else acc) init l =
      (l.filter (fun x => decide (P x))).reverse ++ init := foldl_cons_filter_prop P init l

theorem foldl_cons_filter_not_ir (P : a.denote → Prop) [DecidablePred P] (init : (Ty.list a).denote) (l : List a.denote) :
    List.foldl (fun (acc : (Ty.list a).denote) x => if P x then acc else x :: acc) init l =
      (l.filter (fun x => !decide (P x))).reverse ++ init := foldl_cons_filter_not P init l

theorem foldl_find_rev_ir (p : a.denote → Bool) (init : (Ty.option a).denote) (l : List a.denote) :
    List.foldl (fun (acc : (Ty.option a).denote) x => if p x = true then some x else acc) init l.reverse =
      (l.find? p).or init := foldl_find_rev p init l

theorem foldl_find_rev_prop_ir (P : a.denote → Prop) [DecidablePred P] (init : (Ty.option a).denote) (l : List a.denote) :
    List.foldl (fun (acc : (Ty.option a).denote) x => if P x then some x else acc) init l.reverse =
      (l.find? (fun x => decide (P x))).or init := foldl_find_rev_prop P init l

theorem foldr_find_ir (p : a.denote → Bool) (init : (Ty.option a).denote) (l : List a.denote) :
    List.foldr (fun x (acc : (Ty.option a).denote) => if p x = true then some x else acc) init l =
      (l.find? p).or init := foldr_find p init l

theorem foldr_find_prop_ir (P : a.denote → Prop) [DecidablePred P] (init : (Ty.option a).denote) (l : List a.denote) :
    List.foldr (fun x (acc : (Ty.option a).denote) => if P x then some x else acc) init l =
      (l.find? (fun x => decide (P x))).or init := foldr_find_prop P init l

/-- An `Option` is represented component-wise (not `@[simp]`: only the
list-operation step of validation uses it). -/
theorem conv_option_map {α : Type} [ToIR α a] (o : Option α) :
    (ToIR.conv o : (Ty.option a).denote) = o.map (fun x => ToIR.conv x) := by
  cases o <;> rfl

theorem foldl_cons_filter_map_prop_ir {α : Type} (P : α → Prop) [DecidablePred P] (f : α → a.denote)
    (init : (Ty.list a).denote) (l : List α) :
    List.foldl (fun (acc : (Ty.list a).denote) x => if P x then f x :: acc else acc) init l =
      ((l.filter (fun x => decide (P x))).map f).reverse ++ init := foldl_cons_filter_map_prop P f init l

theorem foldl_cons_filter_map_not_ir {α : Type} (P : α → Prop) [DecidablePred P] (f : α → a.denote)
    (init : (Ty.list a).denote) (l : List α) :
    List.foldl (fun (acc : (Ty.list a).denote) x => if P x then acc else f x :: acc) init l =
      ((l.filter (fun x => !decide (P x))).map f).reverse ++ init := foldl_cons_filter_map_not P f init l

end

end DomainC.Verified
