/-!
# Lists keyed by a unique field (#192)

Data deciders keep their entities in lists with a unique key (an id, a sku):
`find?` by key, update by key with `map`, and invariants that the keys stay
unique. These lemmas are the parts every domain otherwise proves again
(approval's `eq_of_id` / `find_mem` / `inv_upd`, reservation's `sku_eq_of` /
`findItem_mem` / `items_upd` / `setStatus_split`).
-/
namespace DomainC.KeyedList

variable {α β : Type}

/-- With unique keys, two members with the same key are the same member. -/
theorem eq_of_key (key : α → β) {l : List α} (hl : (l.map key).Nodup) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (h : key a = key b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (h ▸ List.mem_map_of_mem hb') hl.1
    · exact absurd (h.symm ▸ List.mem_map_of_mem ha') hl.1
    · exact ih hl.2 ha' hb'

/-- What `find?` by key returns is a member with that key. -/
theorem find?_key [DecidableEq β] (key : α → β) {l : List α} {k : β} {a : α}
    (h : l.find? (fun x => key x = k) = some a) : a ∈ l ∧ key a = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A key-preserving update leaves the keys as they were. -/
theorem keys_map (key : α → β) (l : List α) {f : α → α} (hf : ∀ x, key (f x) = key x) :
    (l.map f).map key = l.map key := by
  simp [List.map_map, Function.comp_def, hf]

/-- Updating the members with a given key by a key-preserving function keeps
the keys. -/
theorem keys_update [DecidableEq β] (key : α → β) (l : List α) (k : β) {g : α → α} (hg : ∀ x, key (g x) = key x) :
    (l.map (fun x => if key x = k then g x else x)).map key = l.map key :=
  keys_map key l (fun x => by split <;> simp [hg])

/-- A property of every member survives updating by key, when the updated
members (those with the key) satisfy it after the update. -/
theorem forall_update [DecidableEq β] (key : α → β) {l : List α} {k : β} {g : α → α} {P : α → Prop}
    (hl : ∀ x ∈ l, P x) (hg : ∀ x ∈ l, key x = k → P (g x)) :
    ∀ y ∈ l.map (fun x => if key x = k then g x else x), P y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  split
  · exact hg x hx (by assumption)
  · exact hl x hx

/-- Members other than the updated one are unchanged when nothing has the key. -/
theorem update_absent [DecidableEq β] (key : α → β) {l : List α} {k : β} (g : α → α) (h : ∀ x ∈ l, key x ≠ k) :
    l.map (fun x => if key x = k then g x else x) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, if_neg (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]

/-- With unique keys, updating by the key of a member changes exactly that
member: the list splits as `l₁ ++ a :: l₂` before and `l₁ ++ g a :: l₂` after. -/
theorem update_split [DecidableEq β] (key : α → β) {l : List α} (hn : (l.map key).Nodup) {a : α} (ha : a ∈ l)
    (g : α → α) : ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧
      l.map (fun x => if key x = key a then g x else x) = l₁ ++ g a :: l₂ := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have hfresh : ∀ y ∈ xs, key y ≠ key x := fun y hy he => hn.1 (he ▸ List.mem_map_of_mem hy)
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨[], xs, rfl, by rw [List.map_cons, if_pos rfl, update_absent key g hfresh]; rfl⟩
    · have hne : key x ≠ key a := fun he => hfresh a ha' he.symm
      obtain ⟨l₁, l₂, h1, h2⟩ := ih hn.2 ha'
      exact ⟨x :: l₁, l₂, by rw [h1]; rfl, by rw [List.map_cons, if_neg hne, h2]; rfl⟩

/-- Appending a member with a fresh key keeps the keys unique. -/
theorem nodup_snoc (key : α → β) {l : List α} (hl : (l.map key).Nodup) {a : α}
    (ha : ∀ x ∈ l, key x ≠ key a) : ((l ++ [a]).map key).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hl, by simp, ?_⟩
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  simp at hv; subst hv
  exact ha x hx

end DomainC.KeyedList
