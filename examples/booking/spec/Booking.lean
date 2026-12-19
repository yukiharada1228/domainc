import DomainC.Model.DataDecider
/-!
# Meeting-room booking (third dogfooding example, a project-side domain)

Bookings are half-open time ranges `[start, stop)` per room. Two bookings of
the same room never overlap; every user holds at most `maxActive` bookings;
bookings can be cancelled and rescheduled.
-/
namespace Booking
open DomainC

structure Slot where
  id : Nat
  room : Nat
  user : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

inductive Command where
  | book (id room user start stop : Nat)
  | cancel (id : Nat)
  | reschedule (id start stop : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | booked (id room user start stop : Nat)
  | cancelled (id : Nat)
  | rescheduled (id start stop : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | badRange | duplicateId | overlap | limitReached | unknownBooking
  deriving DecidableEq, Repr

structure State where
  slots : List Slot
  deriving DecidableEq, Repr

def initial : State := { slots := [] }

/-- Bookings per user. -/
def maxActive : Nat := 3

/-- `[a, b)` and `[c, d)` intersect. -/
def clash (a b c d : Nat) : Bool := decide (a < d) && decide (c < b)

def find (s : State) (id : Nat) : Option Slot := s.slots.find? (fun x => x.id = id)

/-- Another booking (not `id`) of `room` intersects `[start, stop)`. -/
def conflicts (s : State) (id room start stop : Nat) : Bool :=
  s.slots.any (fun x => x.id ≠ id && x.room = room && clash x.start x.stop start stop)

def activeOf (s : State) (user : Nat) : Nat := (s.slots.filter (fun x => x.user = user)).length

def decide (s : State) (c : Command) : Except Error (List Event) :=
  match c with
  | .book id room user start stop =>
    if stop ≤ start then .error .badRange
    else if s.slots.any (fun x => x.id = id) then .error .duplicateId
    else if conflicts s id room start stop then .error .overlap
    else if maxActive ≤ activeOf s user then .error .limitReached
    else .ok [.booked id room user start stop]
  | .cancel id =>
    match find s id with
    | none => .error .unknownBooking
    | some _ => .ok [.cancelled id]
  | .reschedule id start stop =>
    match find s id with
    | none => .error .unknownBooking
    | some x =>
      if stop ≤ start then .error .badRange
      else if conflicts s id x.room start stop then .error .overlap
      else .ok [.rescheduled id start stop]

def evolve (s : State) (e : Event) : State :=
  match e with
  | .booked id room user start stop => { slots := s.slots ++ [⟨id, room, user, start, stop⟩] }
  | .cancelled id => { slots := s.slots.filter (fun x => x.id ≠ id) }
  | .rescheduled id start stop =>
    { slots := s.slots.map (fun x => if x.id = id then { x with start := start, stop := stop } else x) }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

/-! ## Invariant -/

/-- Two bookings: different ids, and no overlap when in the same room. -/
def Compatible (a b : Slot) : Prop :=
  a.id ≠ b.id ∧ (a.room = b.room → clash a.start a.stop b.start b.stop = false)

def Inv (s : State) : Prop :=
  s.slots.Pairwise Compatible ∧ (∀ x ∈ s.slots, x.start < x.stop) ∧ ∀ u, activeOf s u ≤ maxActive

theorem clash_comm (a b c d : Nat) : clash a b c d = clash c d a b := by
  simp only [clash]; cases Decidable.decide (a < d) <;> cases Decidable.decide (c < b) <;> rfl

/-- Ids are unique in a pairwise-compatible list. -/
theorem eq_of_id {l : List Slot} (hl : l.Pairwise Compatible) {a b : Slot}
    (ha : a ∈ l) (hb : b ∈ l) (h : a.id = b.id) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd h (hl.1 b hb).1
    · exact absurd h.symm (hl.1 a ha).1
    · exact ih hl.2 ha hb

theorem find_mem {s : State} {id : Nat} {x : Slot} (h : find s id = some x) : x ∈ s.slots ∧ x.id = id := by
  unfold find at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem not_conflicts {s : State} {id room start stop : Nat} (h : conflicts s id room start stop = false)
    {x : Slot} (hx : x ∈ s.slots) (hid : x.id ≠ id) (hroom : x.room = room) :
    clash x.start x.stop start stop = false := by
  unfold conflicts at h
  simp only [List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  have := h x hx
  cases hc : clash x.start x.stop start stop
  · rfl
  · exact absurd ⟨⟨hid, hroom⟩, hc⟩ this

theorem step_preserves : ∀ s c t, Inv s → decider.step s c = .ok t → Inv t :=
  decider.step_preserves_of Inv fun s c evs ⟨hp, hr, hc⟩ hd => by
    simp only [decider] at hd
    cases c with
    | book id room user start stop =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i hrange
      split at hd; · simp at hd
      rename_i hdup
      split at hd; · simp at hd
      rename_i hconf
      split at hd; · simp at hd
      rename_i hlim
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      refine ⟨?_, ?_, ?_⟩
      · refine List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        have hne : a.id ≠ id := by
          intro he; apply hdup; simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨a, ha, he⟩
        exact ⟨hne, fun hroom => not_conflicts (Bool.eq_false_iff.2 hconf) ha hne hroom⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hr x hx
        · simp; omega
      · intro u
        have := hc u
        simp only [activeOf, List.filter_append, List.length_append] at this ⊢
        by_cases hu : user = u
        · subst hu; simp only [activeOf] at hlim; simp; omega
        · simp [hu]; omega
    | cancel id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      refine ⟨hp.filter _, fun x hx => hr x (List.mem_filter.1 hx).1, fun u => ?_⟩
      have := hc u
      simp only [activeOf] at this ⊢
      exact Nat.le_trans (List.filter_sublist.filter _).length_le this
    | reschedule id start stop =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i x hx
      split at hd; · simp at hd
      rename_i hrange
      split at hd; · simp at hd
      rename_i hconf
      simp at hd; subst hd
      have ⟨hxm, hxid⟩ := find_mem hx
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine hp.imp_of_mem fun {a b} ha hb hab => ?_
        obtain ⟨hne, hcl⟩ := hab
        by_cases hai : a.id = id <;> by_cases hbi : b.id = id
        · exact absurd (hai.trans hbi.symm) hne
        · have hax : a = x := eq_of_id hp ha hxm (hai.trans hxid.symm)
          subst hax
          simp only [hai, hbi, if_true, if_false]
          refine ⟨by simpa [← hai] using hne, fun hroom => ?_⟩
          rw [clash_comm]
          exact not_conflicts (Bool.eq_false_iff.2 hconf) hb hbi hroom.symm
        · have hbx : b = x := eq_of_id hp hb hxm (hbi.trans hxid.symm)
          subst hbx
          simp only [hai, hbi, if_true, if_false]
          exact ⟨by simpa [← hbi] using hne, fun hroom => not_conflicts (Bool.eq_false_iff.2 hconf) ha hai hroom⟩
        · simp only [hai, hbi, if_false]; exact ⟨hne, hcl⟩
      · intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        split
        · simp; omega
        · exact hr z hz
      · intro u
        have := hc u
        simp only [activeOf, List.filter_map, List.length_map] at this ⊢
        have hf : (List.filter ((fun x => Decidable.decide (x.user = u)) ∘ fun x => if x.id = id then { x with start := start, stop := stop } else x) s.slots) =
            List.filter (fun x => Decidable.decide (x.user = u)) s.slots := by
          apply List.filter_congr; intro y _; simp only [Function.comp]; split <;> rfl
        rw [hf]; assumption

theorem replay_safe {h : List Event} (hv : decider.Valid h) : Inv (replay h) := by
  rw [replay_eq]
  exact decider.replay_safe Inv (by simp [Inv, decider, initial, activeOf]) step_preserves hv

/-- Two bookings of the same room never overlap. -/
theorem no_overlap {h : List Event} (hv : decider.Valid h) :
    (replay h).slots.Pairwise fun a b => a.room = b.room → clash a.start a.stop b.start b.stop = false :=
  (replay_safe hv).1.imp fun hab => hab.2

/-- Booking ids are unique. -/
theorem ids_unique {h : List Event} (hv : decider.Valid h) :
    ((replay h).slots.map (·.id)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (replay_safe hv).1.imp fun hab => hab.1

/-- No user ever holds more than `maxActive` bookings. -/
theorem within_limit {h : List Event} (hv : decider.Valid h) (u : Nat) : activeOf (replay h) u ≤ maxActive :=
  (replay_safe hv).2.2 u

/-- Every booking is a non-empty range. -/
theorem ranges_valid {h : List Event} (hv : decider.Valid h) : ∀ x ∈ (replay h).slots, x.start < x.stop :=
  (replay_safe hv).2.1

/-! ## Abstraction for the abstract state graph -/

inductive Phase where | free | booked | userAtLimit
  deriving DecidableEq, Repr

/-- No booking / some bookings / some user holds `maxActive` bookings. -/
def absState (s : State) : Phase :=
  if s.slots.any (fun x => maxActive ≤ activeOf s x.user) then .userAtLimit
  else if s.slots.any (fun _ => true) then .booked
  else .free

/-- Bool view of part of the invariant (restricts sampled states). -/
def isValid (s : State) : Bool :=
  s.slots.all (fun x => Decidable.decide (x.start < x.stop) && Decidable.decide (activeOf s x.user ≤ maxActive))

theorem replay_isValid {h : List Event} (hv : decider.Valid h) : isValid (replay h) = true := by
  simp only [isValid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact fun x hx => ⟨ranges_valid hv x hx, within_limit hv x.user⟩

end Booking
