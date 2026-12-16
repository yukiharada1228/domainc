import DomainC.IR.Expr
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

/-- Push `ToIR.conv` into an `if`. -/
theorem conv_ite {α : Type} {τ : Ty} [ToIR α τ] (c : Prop) [Decidable c] (x y : α) :
    (ToIR.conv (if c then x else y) : τ.denote) = if c then ToIR.conv x else ToIR.conv y := by
  split <;> rfl

end DomainC.Verified
