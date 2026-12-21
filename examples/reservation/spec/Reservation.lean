import DomainC.Model.DataDecider
/-!
# Inventory reservations (fifth dogfooding example, a larger domain written
# outside the domainc repository against an unpacked package)

Items carry a stock and the quantity currently reserved. A customer holds a
quantity of an item until a deadline (logical clock), then confirms it before
the deadline, after which it is fulfilled (leaves the stock) or cancelled; an
unconfirmed hold past its deadline can be expired. Holds never exceed the free
stock, and a customer has at most one active reservation per item.
-/
namespace Reservation
open DomainC

inductive Status where | held | confirmed | fulfilled | cancelled | expired
  deriving DecidableEq, Repr

structure Item where
  sku : Nat
  stock : Nat
  reserved : Nat
  deriving DecidableEq, Repr

structure Booking where
  id : Nat
  sku : Nat
  customer : Nat
  qty : Nat
  deadline : Nat
  status : Status
  deriving DecidableEq, Repr

inductive Command where
  | addItem (sku stock : Nat)
  | restock (sku qty : Nat)
  | hold (id sku customer qty ttl : Nat)
  | confirm (id : Nat)
  | cancel (id : Nat)
  | expire (id : Nat)
  | fulfill (id : Nat)
  | tick (n : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | itemAdded (sku stock : Nat)
  | restocked (sku qty : Nat)
  | held (id sku customer qty deadline : Nat)
  | confirmed (id : Nat)
  | cancelled (id sku qty : Nat)
  | expired (id sku qty : Nat)
  | fulfilled (id sku qty : Nat)
  | ticked (now : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | badQuantity | duplicateItem | unknownItem | insufficientStock
  | duplicateBooking | doubleBooking | unknownBooking
  | notHeld | notActive | notConfirmed | holdExpired | notYetDue
  deriving DecidableEq, Repr

structure State where
  items : List Item
  bookings : List Booking
  now : Nat
  deriving DecidableEq, Repr

def initial : State := { items := [], bookings := [], now := 0 }

def findItem (s : State) (sku : Nat) : Option Item := s.items.find? (fun i => i.sku = sku)

def findBooking (s : State) (id : Nat) : Option Booking := s.bookings.find? (fun b => b.id = id)

def isHeld (b : Booking) : Bool :=
  match b.status with
  | .held => true
  | _ => false

def isConfirmed (b : Booking) : Bool :=
  match b.status with
  | .confirmed => true
  | _ => false

def isActive (b : Booking) : Bool :=
  match b.status with
  | .held => true
  | .confirmed => true
  | _ => false

def decide (s : State) (c : Command) : Except Error (List Event) :=
  match c with
  | .addItem sku stock =>
    if s.items.any (fun i => i.sku = sku) then .error .duplicateItem
    else .ok [.itemAdded sku stock]
  | .restock sku qty =>
    if qty = 0 then .error .badQuantity
    else
      match findItem s sku with
      | none => .error .unknownItem
      | some _ => .ok [.restocked sku qty]
  | .hold id sku customer qty ttl =>
    if qty = 0 then .error .badQuantity
    else if ttl = 0 then .error .badQuantity
    else if s.bookings.any (fun b => b.id = id) then .error .duplicateBooking
    else
      match findItem s sku with
      | none => .error .unknownItem
      | some i =>
        if s.bookings.any (fun b => b.customer = customer && b.sku = sku && isActive b) then .error .doubleBooking
        else if i.stock < i.reserved + qty then .error .insufficientStock
        else .ok [.held id sku customer qty (s.now + ttl)]
  | .confirm id =>
    match findBooking s id with
    | none => .error .unknownBooking
    | some b =>
      if !isHeld b then .error .notHeld
      else if b.deadline ≤ s.now then .error .holdExpired
      else .ok [.confirmed id]
  | .cancel id =>
    match findBooking s id with
    | none => .error .unknownBooking
    | some b => if !isActive b then .error .notActive else .ok [.cancelled id b.sku b.qty]
  | .expire id =>
    match findBooking s id with
    | none => .error .unknownBooking
    | some b =>
      if !isHeld b then .error .notHeld
      else if s.now < b.deadline then .error .notYetDue
      else .ok [.expired id b.sku b.qty]
  | .fulfill id =>
    match findBooking s id with
    | none => .error .unknownBooking
    | some b => if !isConfirmed b then .error .notConfirmed else .ok [.fulfilled id b.sku b.qty]
  | .tick n =>
    if n = 0 then .error .badQuantity else .ok [.ticked (s.now + n)]

def setStatus (bs : List Booking) (id : Nat) (st : Status) : List Booking :=
  bs.map (fun b => if b.id = id then { b with status := st } else b)

def release (is : List Item) (sku qty : Nat) : List Item :=
  is.map (fun i => if i.sku = sku then { i with reserved := i.reserved - qty } else i)

def evolve (s : State) (e : Event) : State :=
  match e with
  | .itemAdded sku stock => { s with items := s.items ++ [⟨sku, stock, 0⟩] }
  | .restocked sku qty =>
    { s with items := s.items.map (fun i => if i.sku = sku then { i with stock := i.stock + qty } else i) }
  | .held id sku customer qty deadline =>
    { s with
      items := s.items.map (fun i => if i.sku = sku then { i with reserved := i.reserved + qty } else i)
      bookings := s.bookings ++ [⟨id, sku, customer, qty, deadline, .held⟩] }
  | .confirmed id => { s with bookings := setStatus s.bookings id .confirmed }
  | .cancelled id sku qty =>
    { s with items := release s.items sku qty, bookings := setStatus s.bookings id .cancelled }
  | .expired id sku qty =>
    { s with items := release s.items sku qty, bookings := setStatus s.bookings id .expired }
  | .fulfilled id sku qty =>
    { s with
      items := s.items.map (fun i =>
        if i.sku = sku then { i with stock := i.stock - qty, reserved := i.reserved - qty } else i)
      bookings := setStatus s.bookings id .fulfilled }
  | .ticked now => { s with now := now }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

/-! ## Invariant: unique keys, and nothing reserved beyond the stock -/

def ItemsOk (is : List Item) : Prop := (is.map (·.sku)).Nodup ∧ ∀ i ∈ is, i.reserved ≤ i.stock

def Inv (s : State) : Prop := ItemsOk s.items ∧ (s.bookings.map (·.id)).Nodup

theorem findItem_mem {s : State} {sku : Nat} {i : Item} (h : findItem s sku = some i) :
    i ∈ s.items ∧ i.sku = sku := by
  unfold findItem at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem findBooking_mem {s : State} {id : Nat} {b : Booking} (h : findBooking s id = some b) :
    b ∈ s.bookings ∧ b.id = id := by
  unfold findBooking at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem sku_eq_of {l : List Item} (hl : (l.map (·.sku)).Nodup) {a b : Item}
    (ha : a ∈ l) (hb : b ∈ l) (h : a.sku = b.sku) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (h ▸ List.mem_map_of_mem hb) hl.1
    · exact absurd (h.symm ▸ List.mem_map_of_mem ha) hl.1
    · exact ih hl.2 ha hb

/-- Updating the items with a given sku keeps `ItemsOk` when the update keeps
the sku and the updated items reserve no more than their stock. -/
theorem items_upd {is : List Item} (hs : ItemsOk is) (sku : Nat) (g : Item → Item)
    (hsku : ∀ i, (g i).sku = i.sku) (hg : ∀ i ∈ is, i.sku = sku → (g i).reserved ≤ (g i).stock) :
    ItemsOk (is.map (fun i => if i.sku = sku then g i else i)) := by
  refine ⟨?_, ?_⟩
  · have : (fun i : Item => (if i.sku = sku then g i else i).sku) = (·.sku) := by
      funext i; split <;> simp [hsku]
    simpa [List.map_map, Function.comp_def, this] using hs.1
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    split
    · exact hg i hi (by assumption)
    · exact hs.2 i hi

theorem release_ok {is : List Item} (hs : ItemsOk is) (sku qty : Nat) : ItemsOk (release is sku qty) :=
  items_upd hs sku (fun i => { i with reserved := i.reserved - qty }) (fun _ => rfl)
    (fun i hi _ => by have := hs.2 i hi; simp only; omega)

theorem setStatus_ids (bs : List Booking) (id : Nat) (st : Status) :
    (setStatus bs id st).map (·.id) = bs.map (·.id) := by
  have : (fun b : Booking => (if b.id = id then { b with status := st } else b).id) = (·.id) := by
    funext b; split <;> rfl
  simp [setStatus, List.map_map, Function.comp_def, this]

theorem step_preserves : ∀ s c t, Inv s → decider.step s c = .ok t → Inv t :=
  decider.step_preserves_of Inv fun s c evs hs hd => by
    simp only [decider] at hd
    cases c with
    | addItem sku stock =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i hdup
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv, ItemsOk]
      refine ⟨⟨?_, ?_⟩, hs.2⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hs.1.1, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_map, List.map_cons, List.map_nil, List.mem_singleton] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        subst hb
        intro he; apply hdup; simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨x, hx, he⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hs.1.2 x hx
        · simp
    | restock sku qty =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      refine ⟨items_upd hs.1 sku (fun i => { i with stock := i.stock + qty }) (fun _ => rfl) ?_, hs.2⟩
      intro i hi _; have := hs.1.2 i hi; simp only; omega
    | hold id sku customer qty ttl =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      rename_i hdupb
      split at hd; · simp at hd
      rename_i i hf
      split at hd; · simp at hd
      split at hd; · simp at hd
      rename_i hroom
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      refine ⟨items_upd hs.1 sku (fun i => { i with reserved := i.reserved + qty }) (fun _ => rfl) ?_, ?_⟩
      · intro x hx hxs
        have ⟨hi, his⟩ := findItem_mem hf
        have hxi := sku_eq_of hs.1.1 hx hi (hxs.trans his.symm); subst hxi
        simp only; omega
      · rw [List.map_append, List.nodup_append]
        refine ⟨hs.2, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_map, List.map_cons, List.map_nil, List.mem_singleton] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        subst hb
        intro he; apply hdupb; simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨x, hx, he⟩
    | confirm id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      exact ⟨hs.1, by rw [setStatus_ids]; exact hs.2⟩
    | cancel id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      exact ⟨release_ok hs.1 _ _, by rw [setStatus_ids]; exact hs.2⟩
    | expire id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      exact ⟨release_ok hs.1 _ _, by rw [setStatus_ids]; exact hs.2⟩
    | fulfill id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      refine ⟨items_upd hs.1 _ (fun i => { i with stock := i.stock - _, reserved := i.reserved - _ })
        (fun _ => rfl) ?_, by rw [setStatus_ids]; exact hs.2⟩
      intro i hi _; have := hs.1.2 i hi; simp only; omega
    | tick n =>
      simp only [decide] at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      exact hs

theorem replay_safe {h : List Event} (hv : decider.Valid h) : Inv (replay h) := by
  rw [replay_eq]
  exact decider.replay_safe Inv (by simp [Inv, ItemsOk, decider, initial]) step_preserves hv

/-- No item is ever reserved beyond its stock (no overselling). -/
theorem no_oversell {h : List Event} (hv : decider.Valid h) :
    ∀ i ∈ (replay h).items, i.reserved ≤ i.stock :=
  (replay_safe hv).1.2

/-- Item skus are unique. -/
theorem skus_unique {h : List Event} (hv : decider.Valid h) : ((replay h).items.map (·.sku)).Nodup :=
  (replay_safe hv).1.1

/-- Booking ids are unique. -/
theorem bookings_unique {h : List Event} (hv : decider.Valid h) :
    ((replay h).bookings.map (·.id)).Nodup :=
  (replay_safe hv).2

/-- A hold succeeds only when the item has the free stock for it. -/
theorem hold_requires_stock {s : State} {id sku customer qty ttl : Nat} {evs : List Event}
    (hd : decide s (.hold id sku customer qty ttl) = .ok evs) :
    ∃ i, findItem s sku = some i ∧ i.reserved + qty ≤ i.stock := by
  simp only [decide] at hd
  split at hd; · simp at hd
  split at hd; · simp at hd
  split at hd; · simp at hd
  split at hd; · simp at hd
  rename_i i hf
  split at hd; · simp at hd
  split at hd; · simp at hd
  rename_i hroom
  exact ⟨i, hf, by omega⟩

/-- A hold succeeds only when the customer has no active booking of that item
(no double booking). -/
theorem no_double_booking {s : State} {id sku customer qty ttl : Nat} {evs : List Event}
    (hd : decide s (.hold id sku customer qty ttl) = .ok evs) :
    ∀ b ∈ s.bookings, b.customer = customer → b.sku = sku → isActive b = false := by
  intro b hb hc hs'
  simp only [decide] at hd
  split at hd; · simp at hd
  split at hd; · simp at hd
  split at hd; · simp at hd
  split at hd; · simp at hd
  split at hd; · simp at hd
  rename_i hnone
  cases ha : isActive b
  · rfl
  · exfalso; apply hnone
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨b, hb, ⟨hc, hs'⟩, ha⟩

/-- A confirmation succeeds only for a held booking before its deadline. -/
theorem confirm_before_deadline {s : State} {id : Nat} {evs : List Event}
    (hd : decide s (.confirm id) = .ok evs) :
    ∃ b, findBooking s id = some b ∧ isHeld b = true ∧ s.now < b.deadline := by
  simp only [decide] at hd
  split at hd; · simp at hd
  rename_i b hf
  split at hd; · simp at hd
  rename_i hh
  split at hd; · simp at hd
  rename_i hdl
  exact ⟨b, hf, by simpa using hh, by omega⟩

/-- Expiry succeeds only for a held booking whose deadline has passed. -/
theorem expire_requires_due {s : State} {id : Nat} {evs : List Event}
    (hd : decide s (.expire id) = .ok evs) :
    ∃ b, findBooking s id = some b ∧ isHeld b = true ∧ b.deadline ≤ s.now := by
  simp only [decide] at hd
  split at hd; · simp at hd
  rename_i b hf
  split at hd; · simp at hd
  rename_i hh
  split at hd; · simp at hd
  rename_i hdl
  exact ⟨b, hf, by simpa using hh, by omega⟩

/-- The booking a command acts on, if any. -/
def target (c : Command) : Option Nat :=
  match c with
  | .hold id _ _ _ _ => some id
  | .confirm id => some id
  | .cancel id => some id
  | .expire id => some id
  | .fulfill id => some id
  | _ => none

/-- A booking that has left the active states can no longer be changed:
every command on it fails. -/
theorem closed_frozen {s : State} {id : Nat} {b : Booking} (hf : findBooking s id = some b)
    (hclosed : isActive b = false) (c : Command) (hc : target c = some id) :
    ∃ e, decide s c = .error e := by
  have ⟨hb, hbid⟩ := findBooking_mem hf
  have hh : isHeld b = false := by
    unfold isActive at hclosed; unfold isHeld; split at hclosed <;> simp_all
  have hcf : isConfirmed b = false := by
    unfold isActive at hclosed; unfold isConfirmed; split at hclosed <;> simp_all
  cases c with
  | hold i sk cu q t =>
    simp only [target, Option.some.injEq] at hc; subst hc
    simp only [decide]
    have : s.bookings.any (fun x => Decidable.decide (x.id = i)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨b, hb, hbid⟩
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · simp [this]
  | confirm i => simp only [target, Option.some.injEq] at hc; subst hc; simp [decide, hf, hh]
  | cancel i => simp only [target, Option.some.injEq] at hc; subst hc; simp [decide, hf, hclosed]
  | expire i => simp only [target, Option.some.injEq] at hc; subst hc; simp [decide, hf, hh]
  | fulfill i => simp only [target, Option.some.injEq] at hc; subst hc; simp [decide, hf, hcf]
  | addItem => simp [target] at hc
  | restock => simp [target] at hc
  | tick => simp [target] at hc

/-! ## Abstraction for the abstract state graph -/

inductive Phase where | idle | open | holding | committed
  deriving DecidableEq, Repr

/-- Some hold / else some confirmed booking / else some item / nothing. -/
def absState (s : State) : Phase :=
  if s.bookings.any (fun b => isHeld b) then .holding
  else if s.bookings.any (fun b => isConfirmed b) then .committed
  else if s.items.any (fun _ => true) then .open
  else .idle

/-- Bool view of the invariant's quantity part (restricts sampled states). -/
def isValid (s : State) : Bool := s.items.all (fun i => i.reserved ≤ i.stock)

theorem replay_isValid {h : List Event} (hv : decider.Valid h) : isValid (replay h) = true := by
  simp only [isValid, List.all_eq_true, decide_eq_true_eq]
  exact no_oversell hv

end Reservation
