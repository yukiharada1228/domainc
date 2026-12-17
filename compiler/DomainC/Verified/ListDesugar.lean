/-!
# Desugared list operations (#111)

The frontend lowers `List.map`, `filter`, `any`, `all`, `find?` and `++` to
`foldl` (the IR has no other list primitive). These lemmas relate the folds
back to the library functions; translation validation rewrites with them.
-/
namespace DomainC.Verified

theorem foldl_cons_map {α β : Type} (f : α → β) (init : List β) (l : List α) :
    List.foldl (fun acc x => f x :: acc) init l = (l.map f).reverse ++ init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem foldl_cons_filter {α : Type} (p : α → Bool) (init : List α) (l : List α) :
    List.foldl (fun acc x => if p x = true then x :: acc else acc) init l = (l.filter p).reverse ++ init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => by_cases h : p x = true <;> simp [ih, h]

theorem foldl_or_any {α : Type} (p : α → Bool) (b : Bool) (l : List α) :
    List.foldl (fun acc x => acc || p x) b l = (b || l.any p) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.or_assoc]

theorem foldl_and_all {α : Type} (p : α → Bool) (b : Bool) (l : List α) :
    List.foldl (fun acc x => acc && p x) b l = (b && l.all p) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

theorem foldl_find_rev {α : Type} (p : α → Bool) (init : Option α) (l : List α) :
    List.foldl (fun acc x => if p x = true then some x else acc) init l.reverse = (l.find? p).or init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => by_cases h : p x = true <;> simp [ih, h]

/-- `foldl_cons_filter` after `simp` turned the Boolean test into a
proposition. -/
theorem foldl_cons_filter_prop {α : Type} (P : α → Prop) [DecidablePred P] (init : List α) (l : List α) :
    List.foldl (fun acc x => if P x then x :: acc else acc) init l = (l.filter (fun x => decide (P x))).reverse ++ init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [ih, h]

/-- … and with the branches swapped (a negated test). -/
theorem foldl_cons_filter_not {α : Type} (P : α → Prop) [DecidablePred P] (init : List α) (l : List α) :
    List.foldl (fun acc x => if P x then acc else x :: acc) init l = (l.filter (fun x => !decide (P x))).reverse ++ init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [ih, h]

theorem foldl_find_rev_prop {α : Type} (P : α → Prop) [DecidablePred P] (init : Option α) (l : List α) :
    List.foldl (fun acc x => if P x then some x else acc) init l.reverse = (l.find? (fun x => decide (P x))).or init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [ih, h]

/-- `foldl … l.reverse` as `simp` normalises it (`List.foldl_reverse`). -/
theorem foldr_find {α : Type} (p : α → Bool) (init : Option α) (l : List α) :
    List.foldr (fun x acc => if p x = true then some x else acc) init l = (l.find? p).or init := by
  induction l with
  | nil => simp
  | cons x xs ih => by_cases h : p x = true <;> simp [ih, h]

theorem foldr_find_prop {α : Type} (P : α → Prop) [DecidablePred P] (init : Option α) (l : List α) :
    List.foldr (fun x acc => if P x then some x else acc) init l = (l.find? (fun x => decide (P x))).or init := by
  induction l with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [ih, h]

/-- `foldl_cons_filter_prop` / `_not` after `List.foldl_map` moved the
representation into the step: the kept element is `f x`. -/
theorem foldl_cons_filter_map_prop {α β : Type} (P : α → Prop) [DecidablePred P] (f : α → β) (init : List β) (l : List α) :
    List.foldl (fun acc x => if P x then f x :: acc else acc) init l =
      ((l.filter (fun x => decide (P x))).map f).reverse ++ init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [ih, h]

theorem foldl_cons_filter_map_not {α β : Type} (P : α → Prop) [DecidablePred P] (f : α → β) (init : List β) (l : List α) :
    List.foldl (fun acc x => if P x then acc else f x :: acc) init l =
      ((l.filter (fun x => !decide (P x))).map f).reverse ++ init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [ih, h]

end DomainC.Verified
