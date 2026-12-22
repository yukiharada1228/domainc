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

/-! ## Quantity invariant: reserved = the sum of the active bookings' quantities

`no_oversell` is a corollary: the reserved quantity equals what the active
bookings hold, and what they hold never exceeds the stock. -/

/-- What a booking holds of an item: its quantity while active, else nothing. -/
def holds (sku : Nat) (b : Booking) : Nat := if b.sku = sku ∧ isActive b = true then b.qty else 0

/-- The total quantity the active bookings hold of an item. -/
def activeQty (bs : List Booking) (sku : Nat) : Nat := (bs.map (holds sku)).sum

/-- Two active bookings never share a customer and an item. -/
abbrev NoClash (a b : Booking) : Prop :=
  isActive a = true → isActive b = true → ¬(a.customer = b.customer ∧ a.sku = b.sku)

structure QtyInv (s : State) : Prop where
  reserved_eq : ∀ i ∈ s.items, i.reserved = activeQty s.bookings i.sku
  within_stock : ∀ i ∈ s.items, activeQty s.bookings i.sku ≤ i.stock
  known_sku : ∀ b ∈ s.bookings, ∃ i ∈ s.items, i.sku = b.sku
  one_active : s.bookings.Pairwise NoClash

def FullInv (s : State) : Prop := Inv s ∧ QtyInv s

theorem activeQty_split (l r : List Booking) (b : Booking) (k : Nat) :
    activeQty (l ++ b :: r) k = activeQty l k + holds k b + activeQty r k := by
  simp [activeQty, Nat.add_assoc]

theorem activeQty_snoc (bs : List Booking) (b : Booking) (k : Nat) :
    activeQty (bs ++ [b]) k = activeQty bs k + holds k b := by
  simp [activeQty]

theorem activeQty_zero {bs : List Booking} {sku : Nat} (h : ∀ b ∈ bs, b.sku ≠ sku) :
    activeQty bs sku = 0 := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    have hx : holds sku x = 0 := by simp [holds, h x (by simp)]
    have := ih (fun b hb => h b (by simp [hb]))
    simp only [activeQty, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem setStatus_cons (x : Booking) (xs : List Booking) (id : Nat) (st : Status) :
    setStatus (x :: xs) id st = (if x.id = id then { x with status := st } else x) :: setStatus xs id st :=
  rfl

theorem setStatus_other {bs : List Booking} {id : Nat} (st : Status) (h : ∀ b ∈ bs, b.id ≠ id) :
    setStatus bs id st = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rw [setStatus_cons, if_neg (h x (by simp)), ih (fun b hb => h b (by simp [hb]))]

/-- With unique ids, `setStatus` changes exactly the booking with that id. -/
theorem setStatus_split {bs : List Booking} (hn : (bs.map (·.id)).Nodup) {b : Booking} (hb : b ∈ bs)
    (st : Status) : ∃ l r, bs = l ++ b :: r ∧ setStatus bs b.id st = l ++ { b with status := st } :: r := by
  induction bs with
  | nil => simp at hb
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have hfresh : ∀ y ∈ xs, y.id ≠ x.id := fun y hy he => hn.1 (he ▸ List.mem_map_of_mem hy)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨[], xs, rfl, by rw [setStatus_cons, if_pos rfl, setStatus_other st hfresh]; rfl⟩
    · have hne : x.id ≠ b.id := fun he => hfresh b hb he.symm
      obtain ⟨l, r, h1, h2⟩ := ih hn.2 hb
      exact ⟨x :: l, r, by rw [h1]; rfl, by rw [setStatus_cons, if_neg hne, h2]; rfl⟩

/-- Replacing a booking by one with the same customer and item that is active
only if the original was keeps `NoClash` pairwise. -/
theorem noClash_replace {l r : List Booking} {b b' : Booking} (h : (l ++ b :: r).Pairwise NoClash)
    (hc : b'.customer = b.customer) (hs : b'.sku = b.sku)
    (ha : isActive b' = true → isActive b = true) : (l ++ b' :: r).Pairwise NoClash := by
  rw [List.pairwise_append, List.pairwise_cons] at h ⊢
  obtain ⟨hl, ⟨hb, hr⟩, hlr⟩ := h
  refine ⟨hl, ⟨fun y hy h1 h2 => ?_, hr⟩, fun x hx y hy => ?_⟩
  · rw [hc, hs]; exact hb y hy (ha h1) h2
  · rcases List.mem_cons.mp hy with rfl | hy
    · intro h1 h2; rw [hc, hs]; exact hlr x hx _ (by simp) h1 (ha h2)
    · exact hlr x hx y (by simp [hy])

theorem known_replace {is : List Item} {l r : List Booking} {b b' : Booking}
    (h : ∀ x ∈ l ++ b :: r, ∃ i ∈ is, i.sku = x.sku) (hs : b'.sku = b.sku) :
    ∀ x ∈ l ++ b' :: r, ∃ i ∈ is, i.sku = x.sku := by
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact h x (by simp [hx])
  · rw [hs]; exact h b (by simp)
  · exact h x (by simp [hx])

theorem known_map {is : List Item} {F : Item → Item} (hF : ∀ i, (F i).sku = i.sku)
    {bs : List Booking} (h : ∀ b ∈ bs, ∃ i ∈ is, i.sku = b.sku) :
    ∀ b ∈ bs, ∃ i ∈ is.map F, i.sku = b.sku := by
  intro b hb
  obtain ⟨i, hi, he⟩ := h b hb
  exact ⟨F i, List.mem_map_of_mem hi, by rw [hF, he]⟩

theorem active_of_held {b : Booking} (h : ¬(!isHeld b) = true) : isActive b = true := by
  cases hb : b.status <;> simp_all [isHeld, isActive]

theorem active_of_confirmed {b : Booking} (h : ¬(!isConfirmed b) = true) : isActive b = true := by
  cases hb : b.status <;> simp_all [isConfirmed, isActive]

theorem holds_closed (k : Nat) (b : Booking) {st : Status} (hst : st ≠ .held ∧ st ≠ .confirmed) :
    holds k { b with status := st } = 0 := by
  cases st <;> simp_all [holds, isActive]

/-- Closing an active booking (cancel / expire / fulfil): the quantity it held
leaves the item's reservation, and nothing else changes. -/
theorem close_split {s : State} {b : Booking} (hs : Inv s) (hq : QtyInv s) (hb : b ∈ s.bookings)
    (hact : isActive b = true) {st : Status} (hst : st ≠ .held ∧ st ≠ .confirmed) :
    ∃ l r, s.bookings = l ++ b :: r ∧ setStatus s.bookings b.id st = l ++ { b with status := st } :: r ∧
      (∀ k, activeQty (setStatus s.bookings b.id st) k + (if b.sku = k then b.qty else 0)
              = activeQty s.bookings k) ∧
      (setStatus s.bookings b.id st).Pairwise NoClash ∧
      (∀ x ∈ setStatus s.bookings b.id st, ∃ i ∈ s.items, i.sku = x.sku) := by
  obtain ⟨l, r, h1, h2⟩ := setStatus_split hs.2 hb st
  refine ⟨l, r, h1, h2, fun k => ?_, ?_, ?_⟩
  · rw [h2, h1, activeQty_split, activeQty_split, holds_closed k b hst]
    by_cases hk : b.sku = k <;> simp [holds, hk, hact]
    omega
  · rw [h2]; have := hq.one_active; rw [h1] at this
    exact noClash_replace this rfl rfl (by simp [isActive]; cases st <;> simp_all)
  · rw [h2]; have := hq.known_sku; rw [h1] at this; exact known_replace this rfl

theorem step_full : ∀ s c t, FullInv s → decider.step s c = .ok t → FullInv t :=
  decider.step_preserves_of FullInv fun s c evs hsq hd => by
    obtain ⟨hs, hq⟩ := hsq
    refine ⟨step_preserves s c _ hs (by simp [DataDecider.step, hd, Except.map]), ?_⟩
    simp only [decider] at hd
    cases c with
    | addItem sku stock =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i hdup
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      have hfresh : ∀ b ∈ s.bookings, b.sku ≠ sku := by
        intro b hb he
        obtain ⟨i, hi, hie⟩ := hq.known_sku b hb
        apply hdup; simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨i, hi, hie.trans he⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun b hb => ?_, hq.one_active⟩
      · rcases List.mem_append.mp hi with hi | hi
        · exact hq.reserved_eq i hi
        · simp at hi; subst hi; simp [activeQty_zero hfresh]
      · rcases List.mem_append.mp hi with hi | hi
        · exact hq.within_stock i hi
        · simp at hi; subst hi; simp [activeQty_zero hfresh]
      · obtain ⟨i, hi, he⟩ := hq.known_sku b hb
        exact ⟨i, List.mem_append_left _ hi, he⟩
    | restock sku qty =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      refine ⟨fun x hx => ?_, fun x hx => ?_,
        known_map (fun i => by split <;> rfl) hq.known_sku, hq.one_active⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        split <;> exact hq.reserved_eq i hi
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have := hq.within_stock i hi
        split <;> simp only <;> omega
    | hold id sku customer qty ttl =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      rename_i fi hf
      split at hd; · simp at hd
      rename_i hnone
      split at hd; · simp at hd
      rename_i hroom
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      have ⟨hfi, hfs⟩ := findItem_mem hf
      have hnew : ∀ k, holds k ⟨id, sku, customer, qty, s.now + ttl, .held⟩ = if sku = k then qty else 0 := by
        intro k; by_cases hk : sku = k <;> simp [holds, hk, isActive]
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun b hb => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have := hq.reserved_eq i hi
        rw [activeQty_snoc, hnew]
        by_cases hk : i.sku = sku
        · simp [hk, this]
        · simp only [hk, if_false, Ne.symm hk]; simpa using this
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        rw [activeQty_snoc, hnew]
        by_cases hk : i.sku = sku
        · have hif := sku_eq_of hs.1.1 hi hfi (hk.trans hfs.symm); subst hif
          have := hq.reserved_eq _ hi
          rw [hk] at this ⊢; simp only [if_true]; omega
        · simp only [hk, if_false, Ne.symm hk]; simpa using hq.within_stock i hi
      · rcases List.mem_append.mp hb with hb | hb
        · exact known_map (fun i => by split <;> rfl) hq.known_sku b hb
        · simp at hb; subst hb
          exact ⟨_, List.mem_map_of_mem hfi, by simp [hfs]⟩
      · rw [List.pairwise_append]
        refine ⟨hq.one_active, by simp, fun a ha y hy h1 _ hcs => ?_⟩
        simp at hy; subst hy
        apply hnone
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨a, ha, ⟨hcs.1, hcs.2⟩, h1⟩
    | confirm id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i b hf
      split at hd; · simp at hd
      rename_i hheld
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      have ⟨hb, hid⟩ := findBooking_mem hf
      subst hid
      have hact := active_of_held hheld
      obtain ⟨l, r, h1, h2⟩ := setStatus_split hs.2 hb .confirmed
      have heq : ∀ k, activeQty (setStatus s.bookings b.id .confirmed) k = activeQty s.bookings k := by
        intro k; rw [h2, h1, activeQty_split, activeQty_split]
        simp only [holds, hact, show isActive { b with status := .confirmed } = true from rfl]
      refine ⟨fun i hi => by rw [heq]; exact hq.reserved_eq i hi,
        fun i hi => by rw [heq]; exact hq.within_stock i hi, ?_, ?_⟩
      · rw [h2]; have := hq.known_sku; rw [h1] at this; exact known_replace this rfl
      · rw [h2]; have := hq.one_active; rw [h1] at this
        exact noClash_replace this rfl rfl (fun _ => hact)
    | cancel id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i b hf
      split at hd; · simp at hd
      rename_i hactb
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, release]
      have ⟨hb, hid⟩ := findBooking_mem hf
      subst hid
      have hact : isActive b = true := by simpa using hactb
      obtain ⟨l, r, _, _, hsum, hpw, hkn⟩ := close_split (st := .cancelled) hs hq hb hact (by simp)
      refine ⟨fun x hx => ?_, fun x hx => ?_, known_map (fun i => by split <;> rfl) hkn, hpw⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have e1 := hq.reserved_eq i hi; have e2 := hsum i.sku
        by_cases hk : i.sku = b.sku
        · simp only [hk, if_true] at e1 e2 ⊢; omega
        · simp only [hk, Ne.symm hk, if_false] at e1 e2 ⊢; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have e1 := hq.within_stock i hi; have e2 := hsum i.sku
        by_cases hk : i.sku = b.sku
        · simp only [hk, if_true] at e1 e2 ⊢; omega
        · simp only [hk, Ne.symm hk, if_false] at e1 e2 ⊢; omega
    | expire id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i b hf
      split at hd; · simp at hd
      rename_i hheld
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, release]
      have ⟨hb, hid⟩ := findBooking_mem hf
      subst hid
      obtain ⟨l, r, _, _, hsum, hpw, hkn⟩ :=
        close_split (st := .expired) hs hq hb (active_of_held hheld) (by simp)
      refine ⟨fun x hx => ?_, fun x hx => ?_, known_map (fun i => by split <;> rfl) hkn, hpw⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have e1 := hq.reserved_eq i hi; have e2 := hsum i.sku
        by_cases hk : i.sku = b.sku
        · simp only [hk, if_true] at e1 e2 ⊢; omega
        · simp only [hk, Ne.symm hk, if_false] at e1 e2 ⊢; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have e1 := hq.within_stock i hi; have e2 := hsum i.sku
        by_cases hk : i.sku = b.sku
        · simp only [hk, if_true] at e1 e2 ⊢; omega
        · simp only [hk, Ne.symm hk, if_false] at e1 e2 ⊢; omega
    | fulfill id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i b hf
      split at hd; · simp at hd
      rename_i hconf
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      have ⟨hb, hid⟩ := findBooking_mem hf
      subst hid
      obtain ⟨l, r, _, _, hsum, hpw, hkn⟩ :=
        close_split (st := .fulfilled) hs hq hb (active_of_confirmed hconf) (by simp)
      refine ⟨fun x hx => ?_, fun x hx => ?_, known_map (fun i => by split <;> rfl) hkn, hpw⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have e1 := hq.reserved_eq i hi; have e2 := hsum i.sku
        by_cases hk : i.sku = b.sku
        · simp only [hk, if_true] at e1 e2 ⊢; omega
        · simp only [hk, Ne.symm hk, if_false] at e1 e2 ⊢; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have e1 := hq.within_stock i hi; have e2 := hsum i.sku
        by_cases hk : i.sku = b.sku
        · simp only [hk, if_true] at e1 e2 ⊢; omega
        · simp only [hk, Ne.symm hk, if_false] at e1 e2 ⊢; omega
    | tick n =>
      simp only [decide] at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      exact ⟨hq.reserved_eq, hq.within_stock, hq.known_sku, hq.one_active⟩

theorem replay_full {h : List Event} (hv : decider.Valid h) : FullInv (replay h) := by
  rw [replay_eq]
  exact decider.replay_safe FullInv
    ⟨by simp [Inv, ItemsOk, decider, initial], by constructor <;> simp [decider, initial]⟩ step_full hv

/-- Each item's reserved quantity is exactly what its active (held or
confirmed) bookings hold. -/
theorem reserved_eq_active {h : List Event} (hv : decider.Valid h) :
    ∀ i ∈ (replay h).items, i.reserved = activeQty (replay h).bookings i.sku :=
  (replay_full hv).2.reserved_eq

/-- The active bookings of an item never hold more than its stock. -/
theorem active_within_stock {h : List Event} (hv : decider.Valid h) :
    ∀ i ∈ (replay h).items, activeQty (replay h).bookings i.sku ≤ i.stock :=
  (replay_full hv).2.within_stock

/-- Every booking refers to an existing item. -/
theorem bookings_known {h : List Event} (hv : decider.Valid h) :
    ∀ b ∈ (replay h).bookings, ∃ i ∈ (replay h).items, i.sku = b.sku :=
  (replay_full hv).2.known_sku

theorem pairwise_pick {l : List Booking} (h : l.Pairwise NoClash) {a b : Booking}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : NoClash a b ∨ NoClash b a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact .inl (h.1 _ hb')
    · exact .inr (h.1 _ ha')
    · exact ih h.2 ha' hb'

/-- A customer has at most one active booking of an item in every reachable
state (`no_double_booking` is the matching guard on `hold`). -/
theorem one_active_per_item {h : List Event} (hv : decider.Valid h) :
    ∀ a ∈ (replay h).bookings, ∀ b ∈ (replay h).bookings, isActive a = true → isActive b = true →
      a.customer = b.customer → a.sku = b.sku → a = b := by
  intro a ha b hb h1 h2 hc hs
  refine Classical.byContradiction fun hne => ?_
  rcases pairwise_pick (replay_full hv).2.one_active ha hb hne with p | p
  · exact p h1 h2 ⟨hc, hs⟩
  · exact p h2 h1 ⟨hc.symm, hs.symm⟩

/-- No item is ever reserved beyond its stock (no overselling): a corollary of
the quantity equation and the bound on what active bookings hold. -/
theorem no_oversell {h : List Event} (hv : decider.Valid h) :
    ∀ i ∈ (replay h).items, i.reserved ≤ i.stock := fun i hi =>
  (reserved_eq_active hv i hi) ▸ active_within_stock hv i hi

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
