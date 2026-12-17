import DomainC.Model.DataDecider
/-!
# Inventory allocation (second dogfooding example)

Multiple SKUs and orders. Reservations hold stock for an order; only reserved
stock can be shipped; stock-count adjustments are recorded with a reason.
-/
namespace Domain.Inventory
open DomainC

structure Stock where
  sku : Nat
  onHand : Nat
  reserved : Nat
  incoming : Nat
  deriving DecidableEq, Repr

structure Reservation where
  order : Nat
  sku : Nat
  qty : Nat
  deriving DecidableEq, Repr

inductive Reason where | damaged | lost | found | recount
  deriving DecidableEq, Repr

inductive Command where
  | expect (sku qty : Nat)
  | receive (sku qty : Nat)
  | reserve (order sku qty : Nat)
  | release (order : Nat)
  | ship (order : Nat)
  | adjust (sku counted : Nat) (reason : Reason)
  deriving DecidableEq, Repr

inductive Event where
  | expected (sku qty : Nat)
  | received (sku qty : Nat)
  | reserved (order sku qty : Nat)
  | released (order sku qty : Nat)
  | shipped (order sku qty : Nat)
  | adjusted (sku before after : Nat) (reason : Reason)
  deriving DecidableEq, Repr

inductive Error where
  | zeroQty | unknownSku | insufficient | duplicateOrder | unknownOrder | belowReserved | noChange
  deriving DecidableEq, Repr

structure State where
  stocks : List Stock
  reservations : List Reservation
  deriving DecidableEq, Repr

def initial : State := { stocks := [], reservations := [] }

def findStock (s : State) (sku : Nat) : Option Stock := s.stocks.find? (fun st => st.sku = sku)
def findRes (s : State) (order : Nat) : Option Reservation := s.reservations.find? (fun r => r.order = order)

/-- The stock record of `sku` (zero when the SKU has not been seen). -/
def getStock (s : State) (sku : Nat) : Stock :=
  match findStock s sku with
  | none => ⟨sku, 0, 0, 0⟩
  | some st => st

def decide (s : State) (c : Command) : Except Error (List Event) :=
  match c with
  | .expect sku q => if q = 0 then .error .zeroQty else .ok [.expected sku q]
  | .receive sku q => if q = 0 then .error .zeroQty else .ok [.received sku q]
  | .reserve o sku q =>
    if q = 0 then .error .zeroQty
    else match findRes s o with
      | some _ => .error .duplicateOrder
      | none => match findStock s sku with
        | none => .error .unknownSku
        | some st => if st.reserved + q ≤ st.onHand then .ok [.reserved o sku q] else .error .insufficient
  | .release o => match findRes s o with
    | none => .error .unknownOrder
    | some r => .ok [.released o r.sku r.qty]
  | .ship o => match findRes s o with
    | none => .error .unknownOrder
    | some r =>
      -- only reserved stock can leave the warehouse
      if r.qty ≤ (getStock s r.sku).reserved then .ok [.shipped o r.sku r.qty] else .error .insufficient
  | .adjust sku n why => match findStock s sku with
    | none => .error .unknownSku
    | some st =>
      if n < st.reserved then .error .belowReserved
      else if n = st.onHand then .error .noChange
      else .ok [.adjusted sku st.onHand n why]

/-- Replace the record of `st.sku`, or append it for a new SKU. -/
def putStock (s : State) (st : Stock) : List Stock :=
  if s.stocks.any (fun x => x.sku = st.sku) then s.stocks.map (fun x => if x.sku = st.sku then st else x)
  else s.stocks ++ [st]

def evolve (s : State) (e : Event) : State :=
  match e with
  | .expected sku q =>
    let st := getStock s sku
    { s with stocks := putStock s { st with incoming := st.incoming + q } }
  | .received sku q =>
    let st := getStock s sku
    { s with stocks := putStock s { st with onHand := st.onHand + q, incoming := st.incoming - q } }
  | .reserved o sku q =>
    let st := getStock s sku
    { stocks := putStock s { st with reserved := st.reserved + q }, reservations := s.reservations ++ [⟨o, sku, q⟩] }
  | .released o sku q =>
    let st := getStock s sku
    { stocks := putStock s { st with reserved := st.reserved - q }, reservations := s.reservations.filter (fun r => r.order ≠ o) }
  | .shipped o sku q =>
    let st := getStock s sku
    { stocks := putStock s { st with reserved := st.reserved - q, onHand := st.onHand - q },
      reservations := s.reservations.filter (fun r => r.order ≠ o) }
  | .adjusted sku _ n _ =>
    let st := getStock s sku
    { s with stocks := putStock s { st with onHand := n } }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

/-! ## Invariants -/

/-- Every SKU: reserved ≤ on hand; and no order is reserved twice. -/
def Inv (s : State) : Prop :=
  (∀ st ∈ s.stocks, st.reserved ≤ st.onHand) ∧ (s.reservations.map (·.order)).Nodup

theorem getStock_ok (s : State) (sku : Nat) (h : ∀ st ∈ s.stocks, st.reserved ≤ st.onHand) :
    (getStock s sku).reserved ≤ (getStock s sku).onHand := by
  unfold getStock findStock
  split
  · simp
  · rename_i st hf; exact h st (List.mem_of_find?_eq_some hf)

theorem mem_putStock {s : State} {st x : Stock} (hx : x ∈ putStock s st) : x ∈ s.stocks ∨ x = st := by
  unfold putStock at hx
  split at hx
  · simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    split <;> simp_all
  · simp only [List.mem_append, List.mem_singleton] at hx; exact hx

theorem putStock_ok {s : State} {st : Stock} (h : ∀ x ∈ s.stocks, x.reserved ≤ x.onHand)
    (hst : st.reserved ≤ st.onHand) : ∀ x ∈ putStock s st, x.reserved ≤ x.onHand := by
  intro x hx
  rcases mem_putStock hx with h' | rfl
  · exact h x h'
  · exact hst

theorem nodup_filter_order (rs : List Reservation) (o : Nat) (h : (rs.map (·.order)).Nodup) :
    ((rs.filter (fun r => r.order ≠ o)).map (·.order)).Nodup := by
  exact (List.filter_sublist.map _).nodup h

/-- Reserving needs the order to be new: the new id is not among the old ones. -/
theorem findRes_none {s : State} {o : Nat} (h : findRes s o = none) : o ∉ s.reservations.map (·.order) := by
  unfold findRes at h
  simp only [List.find?_eq_none, decide_eq_true_eq] at h
  simp only [List.mem_map, not_exists, not_and]
  intro r hr heq; exact h r hr heq

theorem step_preserves : ∀ s c t, Inv s → decider.step s c = .ok t → Inv t :=
  decider.step_preserves_of Inv fun s c evs ⟨hs, hn⟩ hd => by
    simp only [decider] at hd
    cases c with
    | expect sku q =>
      simp only [decide] at hd; split at hd <;> simp at hd; subst hd
      have := getStock_ok s sku hs
      exact ⟨putStock_ok hs (by simpa using this), hn⟩
    | receive sku q =>
      simp only [decide] at hd; split at hd <;> simp at hd; subst hd
      have := getStock_ok s sku hs
      exact ⟨putStock_ok hs (by simp; omega), hn⟩
    | reserve o sku q =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      rename_i hres
      split at hd; · simp at hd
      rename_i st hst
      split at hd <;> simp at hd; subst hd
      rename_i hle
      have hg : getStock s sku = st := by simp [getStock, hst]
      refine ⟨putStock_ok hs (by simp [hg]; omega), ?_⟩
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.2 ⟨hn, by simp, ?_⟩
      have hnew := findRes_none hres
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      intro heq; subst heq; exact hnew ha
    | release o =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i r _
      simp at hd; subst hd
      have := getStock_ok s r.sku hs
      exact ⟨putStock_ok hs (by simp [decider, DataDecider.evolveAll, evolve]; omega), nodup_filter_order _ _ hn⟩
    | ship o =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i r _
      split at hd <;> simp at hd; subst hd
      rename_i hq
      have := getStock_ok s r.sku hs
      exact ⟨putStock_ok hs (by simp [decider, DataDecider.evolveAll, evolve]; omega), nodup_filter_order _ _ hn⟩
    | adjust sku n why =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i st hst
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      rename_i hlt _
      have hg : getStock s sku = st := by simp [getStock, hst]
      exact ⟨putStock_ok hs (by simp [hg]; omega), hn⟩

theorem replay_safe {h : List Event} (hv : decider.Valid h) : Inv (replay h) := by
  rw [replay_eq]
  exact decider.replay_safe Inv (by simp [Inv, decider, initial]) step_preserves hv

/-- No SKU ever has more reserved than on hand (stock never goes negative). -/
theorem reserved_le_onHand {h : List Event} (hv : decider.Valid h) :
    ∀ st ∈ (replay h).stocks, st.reserved ≤ st.onHand := (replay_safe hv).1

/-- An order is reserved at most once. -/
theorem orders_unique {h : List Event} (hv : decider.Valid h) :
    ((replay h).reservations.map (·.order)).Nodup := (replay_safe hv).2

/-- Shipping emits exactly the reservation of the order, and only when it is
covered by the SKU's reserved stock. -/
theorem ship_only_reserved (s : State) (o : Nat) (evs : List Event) (h : decide s (.ship o) = .ok evs) :
    ∃ r, findRes s o = some r ∧ r.qty ≤ (getStock s r.sku).reserved ∧ evs = [.shipped o r.sku r.qty] := by
  simp only [decide] at h
  split at h
  · simp at h
  · rename_i r hr
    split at h
    · simp at h; exact ⟨r, hr, by assumption, h.symm⟩
    · simp at h

/-- A stock-count adjustment is recorded with its reason and both counts. -/
theorem adjust_records_reason (s : State) (sku n : Nat) (why : Reason) (evs : List Event)
    (h : decide s (.adjust sku n why) = .ok evs) :
    evs = [.adjusted sku (getStock s sku).onHand n why] := by
  simp only [decide] at h
  split at h
  · simp at h
  · rename_i st hst
    have hg : getStock s sku = st := by simp [getStock, hst]
    split at h; · simp at h
    split at h; · simp at h
    simp at h; rw [hg]; exact h.symm

/-! ## Abstraction for the abstract state graph (`graph --abstract`) -/

inductive Phase where | empty | stocked | allocated
  deriving DecidableEq, Repr

/-- Nothing on hand / stock but no reservation / some stock reserved. -/
def absState (s : State) : Phase :=
  if s.reservations.any (fun _ => true) then .allocated
  else if s.stocks.any (fun st => 0 < st.onHand) then .stocked
  else .empty

/-- Bool view of the invariant (restricts sampled states). -/
def isValid (s : State) : Bool :=
  s.stocks.all (fun st => st.reserved ≤ st.onHand)

theorem replay_isValid {h : List Event} (hv : decider.Valid h) : isValid (replay h) = true := by
  simp only [isValid, List.all_eq_true, decide_eq_true_eq]
  exact reserved_le_onHand hv

end Domain.Inventory
