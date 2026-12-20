import DomainC.Model.DataDecider
/-!
# Expense approval workflow (fourth dogfooding example, written outside the
# domainc repository against an unpacked package)

A request is submitted with an amount, collects approvals, can be sent back
(which voids its approvals), resubmitted, withdrawn, and finalized once it has
the number of approvals its amount requires.
-/
namespace Approval
open DomainC

inductive Status where | pending | returned | withdrawn | finalized
  deriving DecidableEq, Repr

structure Request where
  id : Nat
  applicant : Nat
  amount : Nat
  approvals : List Nat
  status : Status
  deriving DecidableEq, Repr

inductive Command where
  | submit (id applicant amount : Nat)
  | approve (id approver : Nat)
  | sendBack (id : Nat)
  | resubmit (id amount : Nat)
  | withdraw (id : Nat)
  | finalize (id : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | submitted (id applicant amount : Nat)
  | approved (id approver : Nat)
  | sentBack (id : Nat)
  | resubmitted (id amount : Nat)
  | withdrawn (id : Nat)
  | finalized (id : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | badAmount | duplicateId | unknownRequest | notPending | notReturned
  | selfApproval | alreadyApproved | insufficientApprovals | closed
  deriving DecidableEq, Repr

structure State where
  requests : List Request
  deriving DecidableEq, Repr

def initial : State := { requests := [] }

/-- Amounts at or above this need two approvals. -/
def threshold : Nat := 100000

def required (amount : Nat) : Nat := if amount < threshold then 1 else 2

def find (s : State) (id : Nat) : Option Request := s.requests.find? (fun r => r.id = id)

def isPending (r : Request) : Bool :=
  match r.status with
  | .pending => true
  | _ => false

def isOpen (r : Request) : Bool :=
  match r.status with
  | .pending => true
  | .returned => true
  | _ => false

def decide (s : State) (c : Command) : Except Error (List Event) :=
  match c with
  | .submit id applicant amount =>
    if amount = 0 then .error .badAmount
    else if s.requests.any (fun r => r.id = id) then .error .duplicateId
    else .ok [.submitted id applicant amount]
  | .approve id approver =>
    match find s id with
    | none => .error .unknownRequest
    | some r =>
      if !isPending r then .error .notPending
      else if approver = r.applicant then .error .selfApproval
      else if r.approvals.any (fun a => a = approver) then .error .alreadyApproved
      else .ok [.approved id approver]
  | .sendBack id =>
    match find s id with
    | none => .error .unknownRequest
    | some r => if !isPending r then .error .notPending else .ok [.sentBack id]
  | .resubmit id amount =>
    match find s id with
    | none => .error .unknownRequest
    | some r =>
      match r.status with
      | .returned => if amount = 0 then .error .badAmount else .ok [.resubmitted id amount]
      | _ => .error .notReturned
  | .withdraw id =>
    match find s id with
    | none => .error .unknownRequest
    | some r => if !isOpen r then .error .closed else .ok [.withdrawn id]
  | .finalize id =>
    match find s id with
    | none => .error .unknownRequest
    | some r =>
      if !isPending r then .error .notPending
      else if r.approvals.length < required r.amount then .error .insufficientApprovals
      else .ok [.finalized id]

def evolve (s : State) (e : Event) : State :=
  match e with
  | .submitted id applicant amount =>
    { requests := s.requests ++ [⟨id, applicant, amount, [], .pending⟩] }
  | .approved id approver =>
    { requests := s.requests.map (fun r => if r.id = id then { r with approvals := r.approvals ++ [approver] } else r) }
  | .sentBack id =>
    { requests := s.requests.map (fun r => if r.id = id then { r with approvals := [], status := .returned } else r) }
  | .resubmitted id amount =>
    { requests := s.requests.map (fun r => if r.id = id then { r with amount := amount, status := .pending } else r) }
  | .withdrawn id =>
    { requests := s.requests.map (fun r => if r.id = id then { r with status := .withdrawn } else r) }
  | .finalized id =>
    { requests := s.requests.map (fun r => if r.id = id then { r with status := .finalized } else r) }

def replay (h : List Event) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error Event := ⟨initial, decide, evolve⟩

theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl

/-! ## Invariant -/

/-- Per-request facts: no approver twice, never the applicant, and a
finalized request has the approvals its amount requires. -/
def Good (r : Request) : Prop :=
  r.approvals.Nodup ∧ r.applicant ∉ r.approvals ∧ (r.status = .finalized → required r.amount ≤ r.approvals.length)

def Inv (s : State) : Prop := (s.requests.map (·.id)).Nodup ∧ ∀ r ∈ s.requests, Good r

theorem find_mem {s : State} {id : Nat} {r : Request} (h : find s id = some r) : r ∈ s.requests ∧ r.id = id := by
  unfold find at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem isPending_eq {r : Request} (h : isPending r = true) : r.status = .pending := by
  unfold isPending at h; split at h <;> simp_all

/-- Updating the requests with a given id keeps the invariant when the update
keeps ids and makes the updated requests good. -/
theorem inv_upd {s : State} (hs : Inv s) (id : Nat) (g : Request → Request) (hid : ∀ r, (g r).id = r.id)
    (hg : ∀ r ∈ s.requests, r.id = id → Good (g r)) :
    Inv { requests := s.requests.map (fun r => if r.id = id then g r else r) } := by
  refine ⟨?_, ?_⟩
  · have : (fun r : Request => (if r.id = id then g r else r).id) = (·.id) := by
      funext r; split <;> simp [hid]
    simpa [List.map_map, Function.comp_def, this] using hs.1
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    split
    · exact hg r hr (by assumption)
    · exact hs.2 r hr

theorem eq_of_id {l : List Request} (hl : (l.map (·.id)).Nodup) {a b : Request}
    (ha : a ∈ l) (hb : b ∈ l) (h : a.id = b.id) : a = b := by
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

/-- With unique ids, the request found by id is the only one with that id. -/
theorem eq_found {s : State} (hs : Inv s) {id : Nat} {r x : Request} (hf : find s id = some r)
    (hx : x ∈ s.requests) (hxid : x.id = id) : x = r := by
  have ⟨hr, hrid⟩ := find_mem hf
  exact eq_of_id hs.1 hx hr (hxid.trans hrid.symm)

theorem step_preserves : ∀ s c t, Inv s → decider.step s c = .ok t → Inv t :=
  decider.step_preserves_of Inv fun s c evs hs hd => by
    simp only [decider] at hd
    cases c with
    | submit id applicant amount =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      rename_i hdup
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve, Inv]
      refine ⟨?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hs.1, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_map, List.map_cons, List.map_nil, List.mem_singleton] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        subst hb
        intro he; apply hdup; simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨x, hx, he⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hs.2 x hx
        · simp [Good]
    | approve id approver =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i r hf
      split at hd; · simp at hd
      rename_i hp
      split at hd; · simp at hd
      rename_i hself
      split at hd; · simp at hd
      rename_i hdupa
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      refine inv_upd hs id (fun r => { r with approvals := r.approvals ++ [approver] }) (fun _ => rfl) ?_
      intro x hx hxid
      have hxr := eq_found hs hf hx hxid; subst hxr
      have hst := isPending_eq (by simpa using hp)
      obtain ⟨hn, ha, _⟩ := hs.2 x hx
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hn, by simp, ?_⟩
        intro a ha' b hb; simp only [List.mem_singleton] at hb; subst hb
        intro he; subst he; apply hdupa; simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨a, ha', rfl⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨ha, fun he => hself he.symm⟩
      · intro hfin; simp [hst] at hfin
    | sendBack id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      exact inv_upd hs id (fun r => { r with approvals := [], status := .returned }) (fun _ => rfl)
        (fun _ _ _ => by simp [Good])
    | resubmit id amount =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd
      · split at hd; · simp at hd
        simp at hd; subst hd
        simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
        refine inv_upd hs id (fun r => { r with amount := amount, status := .pending }) (fun _ => rfl) ?_
        intro x hx _
        obtain ⟨hn, ha, _⟩ := hs.2 x hx
        exact ⟨hn, ha, by simp⟩
      · simp at hd
    | withdraw id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      split at hd; · simp at hd
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      refine inv_upd hs id (fun r => { r with status := .withdrawn }) (fun _ => rfl) ?_
      intro x hx _
      obtain ⟨hn, ha, _⟩ := hs.2 x hx
      exact ⟨hn, ha, by simp⟩
    | finalize id =>
      simp only [decide] at hd
      split at hd; · simp at hd
      rename_i r hf
      split at hd; · simp at hd
      split at hd; · simp at hd
      rename_i hq
      simp at hd; subst hd
      simp only [DataDecider.evolveAll, List.foldl, decider, evolve]
      refine inv_upd hs id (fun r => { r with status := .finalized }) (fun _ => rfl) ?_
      intro x hx hxid
      have hxr := eq_found hs hf hx hxid; subst hxr
      obtain ⟨hn, ha, _⟩ := hs.2 x hx
      exact ⟨hn, ha, fun _ => by simpa using hq⟩

theorem replay_safe {h : List Event} (hv : decider.Valid h) : Inv (replay h) := by
  rw [replay_eq]
  exact decider.replay_safe Inv (by simp [Inv, decider, initial]) step_preserves hv

/-- No approver approves the same request twice. -/
theorem no_double_approval {h : List Event} (hv : decider.Valid h) :
    ∀ r ∈ (replay h).requests, r.approvals.Nodup :=
  fun r hr => ((replay_safe hv).2 r hr).1

/-- Applicants never approve their own requests. -/
theorem no_self_approval {h : List Event} (hv : decider.Valid h) :
    ∀ r ∈ (replay h).requests, r.applicant ∉ r.approvals :=
  fun r hr => ((replay_safe hv).2 r hr).2.1

/-- Every finalized request holds the approvals its amount requires. -/
theorem finalized_has_quorum {h : List Event} (hv : decider.Valid h) :
    ∀ r ∈ (replay h).requests, r.status = .finalized → required r.amount ≤ r.approvals.length :=
  fun r hr => ((replay_safe hv).2 r hr).2.2

/-- Request ids are unique. -/
theorem ids_unique {h : List Event} (hv : decider.Valid h) : ((replay h).requests.map (·.id)).Nodup :=
  (replay_safe hv).1

/-- Finalizing succeeds only for a pending request with enough approvals. -/
theorem finalize_requires_quorum {s : State} {id : Nat} {evs : List Event}
    (hd : decide s (.finalize id) = .ok evs) :
    ∃ r, find s id = some r ∧ r.status = .pending ∧ required r.amount ≤ r.approvals.length := by
  simp only [decide] at hd
  split at hd; · simp at hd
  rename_i r hf
  split at hd; · simp at hd
  rename_i hp
  split at hd; · simp at hd
  rename_i hq
  exact ⟨r, hf, isPending_eq (by simpa using hp), by omega⟩

/-- Sending a request back voids all of its approvals. -/
theorem sendBack_voids (s : State) (id : Nat) :
    ∀ x ∈ (evolve s (.sentBack id)).requests, x.id = id → x.approvals = [] ∧ x.status = .returned := by
  intro x hx hxid
  simp only [evolve, List.mem_map] at hx
  obtain ⟨r, _, rfl⟩ := hx
  split at hxid <;> simp_all

/-- The request a command acts on. -/
def target (c : Command) : Nat :=
  match c with
  | .submit id _ _ => id
  | .approve id _ => id
  | .sendBack id => id
  | .resubmit id _ => id
  | .withdraw id => id
  | .finalize id => id

/-- A finalized request can no longer be changed: every command on it fails. -/
theorem finalized_frozen {s : State} {id : Nat} {r : Request} (hf : find s id = some r)
    (hfin : r.status = .finalized) (c : Command) (hc : target c = id) : ∃ e, decide s c = .error e := by
  have ⟨hr, hrid⟩ := find_mem hf
  cases c with
  | submit i a m =>
    simp only [target] at hc; subst hc
    simp only [decide]
    have : s.requests.any (fun x => Decidable.decide (x.id = i)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨r, hr, hrid⟩
    split <;> simp [this]
  | approve i a =>
    simp only [target] at hc; subst hc
    simp [decide, hf, isPending, hfin]
  | sendBack i =>
    simp only [target] at hc; subst hc
    simp [decide, hf, isPending, hfin]
  | resubmit i m =>
    simp only [target] at hc; subst hc
    simp [decide, hf, hfin]
  | withdraw i =>
    simp only [target] at hc; subst hc
    simp [decide, hf, isOpen, hfin]
  | finalize i =>
    simp only [target] at hc; subst hc
    simp [decide, hf, isPending, hfin]

/-! ## Abstraction for the abstract state graph -/

inductive Phase where | idle | reviewing | returned | settled
  deriving DecidableEq, Repr

def isReturned (r : Request) : Bool :=
  match r.status with
  | .returned => true
  | _ => false

/-- Some request pending / else some sent back / else some closed / none. -/
def absState (s : State) : Phase :=
  if s.requests.any (fun r => isPending r) then .reviewing
  else if s.requests.any (fun r => isReturned r) then .returned
  else if s.requests.any (fun _ => true) then .settled
  else .idle

/-- Bool view of the per-request invariant (restricts sampled states). -/
def isValid (s : State) : Bool :=
  s.requests.all (fun r => !(r.approvals.any (fun a => a = r.applicant)))

theorem replay_isValid {h : List Event} (hv : decider.Valid h) : isValid (replay h) = true := by
  simp only [isValid, List.all_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  intro r hr a ha he
  subst he
  exact no_self_approval hv r hr ha

end Approval
