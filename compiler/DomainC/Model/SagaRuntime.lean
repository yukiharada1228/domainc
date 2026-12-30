import DomainC.Model.Runtime
import DomainC.Model.Saga
/-!
# Driving a saga, as a model (ADR-0067, stage 2)

The first model with several aggregates. One saga instance coordinates
participant aggregates `a : A`, each with its own decider `D a` (the types
may differ between participants). Runner processes drive the saga:

* the saga's inputs are stored as its own stream (`log`), each with an id
  (`InId`): the result of a command (`reply cid`) or an outside fact or
  participant event (`fact f`). An input is recorded by a conditional
  append (the runner's copy must be the whole stream) that refuses an id
  already recorded;
* the commands the saga sends get deterministic ids (`CmdId`: the position of
  the input that issued them and their position among its commands), so a
  re-sent command has the same id;
* a participant records, in the same atomic write, the id of a saga command
  it accepted (with its events, ADR-0052) **or refused** (`refused`). A
  recorded id is never decided again;
* a result is recorded only when the participant has recorded the id.

Other processes append to the participants at any time (`other`), and runner
processes crash (`crash`). A participant's own read/decide/append is taken
as one atomic step: by ADR-0049 (`append_decided_on_stream`) an accepted
append was decided on the whole stream.

What is proved for every reachable state (`SReachable`):

| theorem | statement |
|---|---|
| `saga_participant_valid`, `saga_participant_safe` | every participant's stream is a valid history: invariants preserved by its `step` hold |
| `saga_command_once` | a saga command is applied or refused at most once by its participant, however often it is re-sent |
| `saga_commands_from_spec` | every saga command a participant applied or refused is one the saga's `react` issued, for that participant |
| `saga_input_once` | every input id is recorded at most once |
| `saga_known_prefix` | a runner's copy is a prefix of the stored inputs: the state it acts on is the fold of a prefix (`saga_state_is_fold`) |
| `saga_log_reachable` | the stored inputs, fed in order, reach a configuration of `Saga.Reachable` (stage 1): the obligations proved there (`Saga.Compensates`, ...) hold for the stored saga (`saga_compensates_stored`) |
| `saga_replies_truthful` | a recorded result says "accepted" exactly when the participant recorded the command as applied, and "refused" exactly when it recorded it as refused, forever |
| `saga_catch_up` | a runner, undisturbed, can record the result of every command issued so far (not liveness) |
| `refusal_not_stable` | why refusals are recorded: a refused command can be accepted later |

At the end, `sexec` performs one action of the model as a function, proved
to take an `SStep` or nothing (`sexec_sound`); its runs are the traces the
generated layers are checked against (stage 3d, `DomainC.SagaGen`).

What this is not: a proof about generated code (that is checked against the
traces, not proved), nor liveness. Time, several saga instances sharing a participant id space,
and the delivery of participant events to the runner (`fact` inputs may be
recorded at any time, with any content that is not a result) are not
modelled.
-/
namespace DomainC.Runtime
open DomainC

-- The instances are declared once for the whole file; not every lemma uses all of them.
set_option linter.unusedSectionVars false

theorem nodup_append_single {α : Type} {l : List α} {x : α} (hl : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup :=
  List.nodup_append.2 ⟨hl, by simp, fun a ha b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact fun h => hx (h ▸ ha)⟩

/-- The id of a command the saga sends: the position of the input that
issued it in the saga's stream, and its position among that input's
commands. -/
abbrev CmdId := Nat × Nat

/-- The id of a saga input: the result of a command, or a fact (an outside
fact or a participant event, identified by the user's `F`, for example the
participant and the version). -/
inductive InId (F : Type) where
  | reply (cid : CmdId)
  | fact (f : F)
  deriving DecidableEq

/-! ## The commands a saga's inputs issue -/

section Issued
variable {SS In Cmd : Type} (G : Saga SS In Cmd)

/-- Commands with ids `(j, n), (j, n+1), …`. -/
def tag (j : Nat) : Nat → List Cmd → List (CmdId × Cmd)
  | _, [] => []
  | n, c :: cs => ((j, n), c) :: tag j (n + 1) cs

/-- The commands issued by inputs `xs`, the first at position `j`, from saga
state `s`, with their ids. -/
def issuedFrom : SS → Nat → List In → List (CmdId × Cmd)
  | _, _, [] => []
  | s, j, x :: xs => tag j 0 (G.react s x).2 ++ issuedFrom (G.react s x).1 (j + 1) xs

/-- The saga state after inputs `xs`. -/
def stateAfter (s : SS) (xs : List In) : SS := xs.foldl (fun s x => (G.react s x).1) s

theorem tag_snd (j n : Nat) (cs : List Cmd) : (tag j n cs).map (·.2) = cs := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih => simp [tag, ih]

theorem mem_tag {j n : Nat} {cs : List Cmd} {e : CmdId × Cmd} (h : e ∈ tag j n cs) :
    e.1.1 = j ∧ n ≤ e.1.2 := by
  induction cs generalizing n with
  | nil => simp [tag] at h
  | cons c cs ih =>
    simp only [tag, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := ih h; omega

theorem tag_keys_nodup (j n : Nat) (cs : List Cmd) : ((tag j n cs).map (·.1)).Nodup := by
  induction cs generalizing n with
  | nil => simp [tag]
  | cons c cs ih =>
    simp only [tag, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih _⟩
    obtain ⟨e, he, hk⟩ := List.mem_map.1 hm
    have := mem_tag he
    rw [hk] at this
    omega

theorem issuedFrom_append (s : SS) (j : Nat) (xs : List In) (x : In) :
    issuedFrom G s j (xs ++ [x]) =
      issuedFrom G s j xs ++ tag (j + xs.length) 0 (G.react (stateAfter G s xs) x).2 := by
  induction xs generalizing s j with
  | nil => simp [issuedFrom, stateAfter]
  | cons y ys ih =>
    simp only [List.cons_append, issuedFrom, ih, List.append_assoc, stateAfter, List.foldl_cons, List.length_cons]
    congr 3
    omega

theorem mem_issuedFrom {s : SS} {j : Nat} {xs : List In} {e : CmdId × Cmd} (h : e ∈ issuedFrom G s j xs) :
    j ≤ e.1.1 ∧ e.1.1 < j + xs.length := by
  induction xs generalizing s j with
  | nil => simp [issuedFrom] at h
  | cons y ys ih =>
    simp only [issuedFrom, List.mem_append] at h
    rcases h with h | h
    · have := mem_tag h; simp; omega
    · have := ih h; simp; omega

theorem issuedFrom_keys_nodup (s : SS) (j : Nat) (xs : List In) : ((issuedFrom G s j xs).map (·.1)).Nodup := by
  induction xs generalizing s j with
  | nil => simp [issuedFrom]
  | cons y ys ih =>
    simp only [issuedFrom, List.map_append]
    refine List.nodup_append.2 ⟨tag_keys_nodup _ _ _, ih _ _, ?_⟩
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hb
    have h1 := mem_tag he
    have h2 := mem_issuedFrom G he'
    rw [hab] at h1
    omega

end Issued

/-! ## The system -/

/-- One saga instance, its participants and its runner processes. -/
structure SSys (A F Pid In : Type) (Ev : A → Type) where
  /-- Each participant's record of appends (ADR-0052): saga commands with
  their id, other appends without. Its stream is `flat`. -/
  part : (a : A) → List (Option CmdId × List (Ev a))
  /-- The ids of the saga commands each participant refused. -/
  refused : A → List CmdId
  /-- The saga's stream: its inputs, with their ids. -/
  log : List (InId F × In)
  /-- What each runner process last read of the saga's stream. -/
  procs : Pid → List (InId F × In)

variable {A F Pid SS In Cmd : Type} {S C E Ev : A → Type}
variable [DecidableEq A] [DecidableEq F] [DecidableEq Pid] [DecidableEq Cmd]

def SSys.init : SSys A F Pid In Ev := ⟨fun _ => [], fun _ => [], [], fun _ => []⟩

def inIds (L : List (InId F × In)) : List (InId F) := L.map (·.1)

/-- The commands the stored inputs `L` issued, with their ids. -/
def sagaIssued (G : Saga SS In Cmd) (L : List (InId F × In)) : List (CmdId × Cmd) :=
  issuedFrom G G.initial 0 (L.map (·.2))

/-- The stage-1 configuration of the stored inputs `L`, fed in order. -/
def cfgOf (G : Saga SS In Cmd) (L : List (InId F × In)) : Saga.Config SS Cmd :=
  (L.map (·.2)).foldl G.feed G.start

/-- The issued commands whose result is not recorded. -/
def pend (G : Saga SS In Cmd) (L : List (InId F × In)) : List Cmd :=
  ((sagaIssued G L).filter (fun e => decide (InId.reply e.1 ∉ inIds L))).map (·.2)

section
variable (D : (a : A) → DataDecider (S a) (C a) (E a) (Ev a)) (G : Saga SS In Cmd)
  (route : Cmd → (a : A) × C a) (mkReply : Cmd → Bool → In)

/-- The atomic actions. -/
inductive SStep : SSys A F Pid In Ev → SSys A F Pid In Ev → Prop
  /-- Another process appends to a participant (decided on its stream). -/
  | other (s : SSys A F Pid In Ev) (a : A) (c : C a) (evs : List (Ev a)) :
      (D a).decide ((D a).replay (flat (s.part a))) c = .ok evs →
      SStep s { s with part := dupd s.part a (s.part a ++ [(none, evs)]) }
  /-- A runner reads the saga's stream. -/
  | read (s : SSys A F Pid In Ev) (i : Pid) : SStep s { s with procs := upd s.procs i s.log }
  /-- A runner stops and starts again with nothing in hand. -/
  | crash (s : SSys A F Pid In Ev) (i : Pid) : SStep s { s with procs := upd s.procs i [] }
  /-- A runner records a fact (not a result), conditionally on its copy
  being the whole stream and the id being new. -/
  | recordFact (s : SSys A F Pid In Ev) (i : Pid) (f : F) (x : In) :
      G.replyTo x = none → InId.fact f ∉ inIds s.log → (s.procs i).length = s.log.length →
      SStep s { s with log := s.log ++ [(.fact f, x)], procs := upd s.procs i (s.log ++ [(.fact f, x)]) }
  /-- A runner sends a command its copy issued; the participant accepts it
  and records its id with the events. -/
  | accept (s : SSys A F Pid In Ev) (i : Pid) (cid : CmdId) (c : Cmd) (evs : List (Ev (route c).1)) :
      (cid, c) ∈ sagaIssued G (s.procs i) → cid ∉ ids (s.part (route c).1) → cid ∉ s.refused (route c).1 →
      (D (route c).1).decide ((D (route c).1).replay (flat (s.part (route c).1))) (route c).2 = .ok evs →
      SStep s { s with part := dupd s.part (route c).1 (s.part (route c).1 ++ [(some cid, evs)]) }
  /-- The participant refuses it and records its id as refused. -/
  | refuse (s : SSys A F Pid In Ev) (i : Pid) (cid : CmdId) (c : Cmd) (e : E (route c).1) :
      (cid, c) ∈ sagaIssued G (s.procs i) → cid ∉ ids (s.part (route c).1) → cid ∉ s.refused (route c).1 →
      (D (route c).1).decide ((D (route c).1).replay (flat (s.part (route c).1))) (route c).2 = .error e →
      SStep s { s with refused := upd s.refused (route c).1 (s.refused (route c).1 ++ [cid]) }
  /-- A runner records the result of a command its copy issued, as the
  participant recorded it, conditionally as for facts. -/
  | recordReply (s : SSys A F Pid In Ev) (i : Pid) (cid : CmdId) (c : Cmd) (ok : Bool) :
      (cid, c) ∈ sagaIssued G (s.procs i) → InId.reply cid ∉ inIds s.log → (s.procs i).length = s.log.length →
      (ok = true → cid ∈ ids (s.part (route c).1)) → (ok = false → cid ∈ s.refused (route c).1) →
      SStep s { s with log := s.log ++ [(.reply cid, mkReply c ok)],
                       procs := upd s.procs i (s.log ++ [(.reply cid, mkReply c ok)]) }

inductive SReachable : SSys A F Pid In Ev → Prop
  | init : SReachable SSys.init
  | step {s t : SSys A F Pid In Ev} : SReachable s → SStep D G route mkReply s t → SReachable t

/-- Several steps in a row. -/
inductive SSteps : SSys A F Pid In Ev → SSys A F Pid In Ev → Prop
  | refl (s : SSys A F Pid In Ev) : SSteps s s
  | tail {s t u : SSys A F Pid In Ev} : SSteps s t → SStep D G route mkReply t u → SSteps s u

/-- What holds in every reachable state. -/
structure SInv (s : SSys A F Pid In Ev) : Prop where
  known : ∀ i, s.procs i <+: s.log
  inNodup : (inIds s.log).Nodup
  replyIssued : ∀ cid, InId.reply cid ∈ inIds s.log → ∃ c, (cid, c) ∈ sagaIssued G s.log
  valid : ∀ a, (D a).Valid (flat (s.part a))
  partNodup : ∀ a, (ids (s.part a)).Nodup
  refNodup : ∀ a, (s.refused a).Nodup
  disjoint : ∀ a cid, cid ∈ ids (s.part a) → cid ∉ s.refused a
  fromSpec : ∀ a cid, (cid ∈ ids (s.part a) ∨ cid ∈ s.refused a) →
    ∃ c, (cid, c) ∈ sagaIssued G s.log ∧ (route c).1 = a
  truthful : ∀ cid x, (InId.reply cid, x) ∈ s.log → ∃ c ok, x = mkReply c ok ∧ (cid, c) ∈ sagaIssued G s.log ∧
    (ok = true → cid ∈ ids (s.part (route c).1)) ∧ (ok = false → cid ∈ s.refused (route c).1)
  reach : G.Reachable (cfgOf G s.log)
  pending : (cfgOf G s.log).outstanding.Perm (pend G s.log)

end

/-! ## Lemmas -/

section Lemmas
variable {D : (a : A) → DataDecider (S a) (C a) (E a) (Ev a)} {G : Saga SS In Cmd}
  {route : Cmd → (a : A) × C a} {mkReply : Cmd → Bool → In}

theorem sagaIssued_append (G : Saga SS In Cmd) (L : List (InId F × In)) (y : InId F × In) :
    sagaIssued G (L ++ [y]) =
      sagaIssued G L ++ tag L.length 0 (G.react (stateAfter G G.initial (L.map (·.2))) y.2).2 := by
  simp [sagaIssued, issuedFrom_append]

theorem sagaIssued_mono (G : Saga SS In Cmd) {L L' : List (InId F × In)} (h : L <+: L') :
    ∀ e ∈ sagaIssued G L, e ∈ sagaIssued G L' := by
  obtain ⟨rest, rfl⟩ := h
  induction rest generalizing L with
  | nil => simp
  | cons y ys ih =>
    intro e he
    have := ih (L := L ++ [y]) e (by rw [sagaIssued_append]; exact List.mem_append_left _ he)
    simpa using this

theorem mem_sagaIssued (G : Saga SS In Cmd) {L : List (InId F × In)} {e : CmdId × Cmd} (h : e ∈ sagaIssued G L) :
    e.1.1 < L.length := by
  have := mem_issuedFrom G h; simpa using this.2

theorem sagaIssued_keys_nodup (G : Saga SS In Cmd) (L : List (InId F × In)) :
    ((sagaIssued G L).map (·.1)).Nodup := issuedFrom_keys_nodup G _ _ _

theorem cfgOf_append (G : Saga SS In Cmd) (L : List (InId F × In)) (y : InId F × In) :
    cfgOf G (L ++ [y]) = G.feed (cfgOf G L) y.2 := by
  simp [cfgOf, List.foldl_append]

theorem feed_state (G : Saga SS In Cmd) (cfg : Saga.Config SS Cmd) (x : In) :
    (G.feed cfg x).state = (G.react cfg.state x).1 := by
  unfold Saga.feed; split <;> rfl

theorem foldl_feed_state (G : Saga SS In Cmd) (xs : List In) (cfg : Saga.Config SS Cmd) :
    (xs.foldl G.feed cfg).state = stateAfter G cfg.state xs := by
  induction xs generalizing cfg with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, feed_state, stateAfter]

theorem cfgOf_state (G : Saga SS In Cmd) (L : List (InId F × In)) :
    (cfgOf G L).state = stateAfter G G.initial (L.map (·.2)) :=
  foldl_feed_state G _ _

/-- Removing the entry with key `k` from a list with unique keys removes one
occurrence of its value. -/
theorem filter_key_perm {α β : Type} [DecidableEq α] [DecidableEq β] {l : List (α × β)} (hl : (l.map (·.1)).Nodup)
    {k : α} {v : β} (hm : (k, v) ∈ l) :
    ((l.filter (fun e => decide (e.1 ≠ k))).map (·.2)).Perm ((l.map (·.2)).erase v) := by
  induction l with
  | nil => simp at hm
  | cons x t ih =>
    obtain ⟨k', v'⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hl
    by_cases hk : k' = k
    · subst hk
      have hv : v' = v := by
        rcases List.mem_cons.1 hm with h | h
        · exact (Prod.mk.inj h).2.symm
        · exact absurd (List.mem_map_of_mem (f := (·.1)) h) hl.1
      subst hv
      have hall : t.filter (fun e => decide (e.1 ≠ k')) = t := by
        rw [List.filter_eq_self]
        intro e he
        simp only [decide_eq_true_eq]
        intro heq
        exact hl.1 (heq ▸ List.mem_map_of_mem he)
      rw [List.filter_cons_of_neg (by simp), hall]
      simp
    · have hm' : (k, v) ∈ t := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd (Prod.mk.inj h).1.symm hk
        · exact h
      have ih' := ih hl.2 hm'
      simp only [List.filter_cons, hk, ne_eq, not_false_eq_true, decide_true, if_true, List.map_cons]
      by_cases hv : v' = v
      · subst hv
        simp only [List.erase_cons_head]
        have hvm : v' ∈ t.map (·.2) := List.mem_map_of_mem (f := (·.2)) hm'
        exact (ih'.cons v').trans (List.perm_cons_erase hvm).symm
      · rw [List.erase_cons_tail (by simpa using hv)]
        exact ih'.cons v'

end Lemmas

/-! ## Every reachable state satisfies `SInv` -/

section Proofs
variable {D : (a : A) → DataDecider (S a) (C a) (E a) (Ev a)} {G : Saga SS In Cmd}
  {route : Cmd → (a : A) × C a} {mkReply : Cmd → Bool → In}

theorem sinv_init : SInv D G route mkReply (SSys.init : SSys A F Pid In Ev) where
  known _ := List.prefix_refl _
  inNodup := by simp [SSys.init, inIds]
  replyIssued := by simp [SSys.init, inIds]
  valid _ := .nil
  partNodup _ := by simp [SSys.init, ids]
  refNodup _ := by simp [SSys.init]
  disjoint _ _ h := by simp [SSys.init, ids] at h
  fromSpec _ _ h := by simp [SSys.init, ids] at h
  truthful _ _ h := by simp [SSys.init] at h
  reach := .start
  pending := by simp [SSys.init, cfgOf, pend, sagaIssued, issuedFrom, Saga.start]

theorem flat_append {K : Type} {Ev' : Type} (l : List (Option K × List Ev')) (k : Option K) (evs : List Ev') :
    flat (l ++ [(k, evs)]) = flat l ++ evs := by
  simp [flat]

theorem ids_append_none {K : Type} {Ev' : Type} (l : List (Option K × List Ev')) (evs : List Ev') :
    ids (l ++ [(none, evs)]) = ids l := by
  simp [ids]

theorem ids_append_some {K : Type} {Ev' : Type} (l : List (Option K × List Ev')) (k : K) (evs : List Ev') :
    ids (l ++ [(some k, evs)]) = ids l ++ [k] := by
  simp [ids]

/-- The saga part of the invariant survives recording an input `y` that the
runner may record. -/
theorem record_pending (hreply : ∀ c ok, G.replyTo (mkReply c ok) = some (c, ok))
    {L : List (InId F × In)} (hreach : G.Reachable (cfgOf G L)) (hperm : (cfgOf G L).outstanding.Perm (pend G L))
    (hissued : ∀ cid, InId.reply cid ∈ inIds L → ∃ c, (cid, c) ∈ sagaIssued G L)
    (y : InId F × In)
    (hy : (∃ f, y.1 = .fact f ∧ G.replyTo y.2 = none) ∨
      (∃ cid c ok, y = (.reply cid, mkReply c ok) ∧ (cid, c) ∈ sagaIssued G L ∧ InId.reply cid ∉ inIds L)) :
    G.Reachable (cfgOf G (L ++ [y])) ∧ (cfgOf G (L ++ [y])).outstanding.Perm (pend G (L ++ [y])) := by
  -- the new commands, and the fact that none of their results is recorded yet
  have hnew : ∀ e ∈ tag L.length 0 (G.react (stateAfter G G.initial (L.map (·.2))) y.2).2,
      InId.reply e.1 ∉ inIds L := by
    intro e he hr
    obtain ⟨c, hc⟩ := hissued _ hr
    have h1 := mem_tag he
    have h2 := mem_sagaIssued G hc
    simp only at h2
    omega
  rw [cfgOf_append]
  rcases hy with ⟨f, hf, hnone⟩ | ⟨cid, c, ok, rfl, hc, hnot⟩
  · refine ⟨.feed _ hreach (by simp [Saga.Admissible, hnone]), ?_⟩
    rw [Saga.feed_none _ hnone, cfgOf_state]
    simp only
    have hfilter : ∀ e : CmdId × Cmd, (InId.reply e.1 ∉ inIds (L ++ [y])) ↔ InId.reply e.1 ∉ inIds L := by
      intro e; simp [inIds, hf]
    simp only [pend, sagaIssued_append, List.filter_append, List.map_append]
    refine List.Perm.append ?_ ?_
    · rw [List.filter_congr (fun e _ => decide_eq_decide.2 (hfilter e))]
      exact hperm
    · rw [List.filter_eq_self.2 (fun e he => by simpa [hfilter] using hnew e he), tag_snd]
  · have hadm : G.Admissible (cfgOf G L) (mkReply c ok) := by
      simp only [Saga.Admissible, hreply]
      apply hperm.symm.subset
      simp only [pend, List.mem_map, List.mem_filter]
      exact ⟨(cid, c), ⟨hc, by simpa using hnot⟩, rfl⟩
    refine ⟨.feed _ hreach hadm, ?_⟩
    rw [Saga.feed_some _ (hreply c ok), cfgOf_state]
    simp only
    have hcid : ∀ e : CmdId × Cmd, (InId.reply e.1 ∉ inIds (L ++ [(InId.reply cid, mkReply c ok)])) ↔
        (InId.reply e.1 ∉ inIds L ∧ e.1 ≠ cid) := by
      intro e; simp [inIds, not_or]
    simp only [pend, sagaIssued_append, List.filter_append, List.map_append]
    refine List.Perm.append ?_ ?_
    · rw [List.filter_congr (fun e _ => decide_eq_decide.2 (hcid e))]
      -- filter by "not recorded", then drop `cid`
      have hsplit : (sagaIssued G L).filter (fun e => decide (InId.reply e.1 ∉ inIds L ∧ e.1 ≠ cid)) =
          ((sagaIssued G L).filter (fun e => decide (InId.reply e.1 ∉ inIds L))).filter
            (fun e => decide (e.1 ≠ cid)) := by
        rw [List.filter_filter]
        congr 1; funext e; simp [Bool.and_comm]
      rw [hsplit]
      have hnodup : (((sagaIssued G L).filter (fun e => decide (InId.reply e.1 ∉ inIds L))).map (·.1)).Nodup :=
        ((List.filter_sublist).map _).nodup (sagaIssued_keys_nodup G L)
      have hmem : (cid, c) ∈ (sagaIssued G L).filter (fun e => decide (InId.reply e.1 ∉ inIds L)) :=
        List.mem_filter.2 ⟨hc, by simpa using hnot⟩
      exact ((filter_key_perm hnodup hmem).trans (hperm.erase c).symm).symm
    · have hall : ∀ e ∈ tag L.length 0 (G.react (stateAfter G G.initial (L.map (·.2))) (mkReply c ok)).2,
          InId.reply e.1 ∉ inIds L ∧ e.1 ≠ cid := by
        intro e he
        refine ⟨hnew e he, fun heq => ?_⟩
        have h1 := mem_tag he
        have h2 := mem_sagaIssued G hc
        rw [heq] at h1
        simp only at h2
        omega
      rw [List.filter_eq_self.2 (fun e he => by simpa [hcid] using hall e he), tag_snd]

theorem SStep.sinv (hreply : ∀ c ok, G.replyTo (mkReply c ok) = some (c, ok))
    {s t : SSys A F Pid In Ev} (h : SInv D G route mkReply s) (st : SStep D G route mkReply s t) :
    SInv D G route mkReply t := by
  cases st with
  | other a c evs hd =>
    refine { h with valid := ?_, partNodup := ?_, disjoint := ?_, fromSpec := ?_, truthful := ?_ } <;> dsimp only
    · intro a'
      by_cases ha : a' = a
      · subst ha; rw [dupd_same, flat_append]; exact .snoc c evs (h.valid a') hd
      · rw [dupd_ne _ _ ha]; exact h.valid a'
    · intro a'
      by_cases ha : a' = a
      · subst ha; rw [dupd_same, ids_append_none]; exact h.partNodup a'
      · rw [dupd_ne _ _ ha]; exact h.partNodup a'
    · intro a' cid hc
      by_cases ha : a' = a
      · subst ha; rw [dupd_same, ids_append_none] at hc; exact h.disjoint a' cid hc
      · rw [dupd_ne _ _ ha] at hc; exact h.disjoint a' cid hc
    · intro a' cid hc
      by_cases ha : a' = a
      · subst ha; rw [dupd_same, ids_append_none] at hc; exact h.fromSpec a' cid hc
      · rw [dupd_ne _ _ ha] at hc; exact h.fromSpec a' cid hc
    · intro cid x hx
      obtain ⟨c', ok, hx', hc', h1, h2⟩ := h.truthful cid x hx
      refine ⟨c', ok, hx', hc', fun hok => ?_, h2⟩
      by_cases ha : (route c').1 = a
      · rw [ha, dupd_same, ids_append_none]; rw [← ha]; exact h1 hok
      · rw [dupd_ne _ _ ha]; exact h1 hok
  | read i =>
    refine { h with known := ?_ }
    intro j; by_cases hj : j = i
    · subst hj; simp [upd]
    · simp [upd, hj]; exact h.known j
  | crash i =>
    refine { h with known := ?_ }
    intro j; by_cases hj : j = i
    · subst hj; simp [upd]
    · simp [upd, hj]; exact h.known j
  | recordFact i f x hnone hnew hlen =>
    have hrec := record_pending hreply h.reach h.pending h.replyIssued (.fact f, x) (.inl ⟨f, rfl, hnone⟩)
    have hmono := sagaIssued_mono G (List.prefix_append s.log [(InId.fact f, x)])
    refine { h with known := ?_, inNodup := ?_, replyIssued := ?_, fromSpec := ?_, truthful := ?_,
                    reach := hrec.1, pending := hrec.2 }
    · intro j; by_cases hj : j = i
      · subst hj; simp [upd]
      · simp only [upd, hj, if_false]; exact (h.known j).trans (List.prefix_append _ _)
    · simp only [inIds, List.map_append, List.map_cons, List.map_nil]
      exact nodup_append_single h.inNodup hnew
    · intro cid hr
      simp only [inIds, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton,
        reduceCtorEq, or_false] at hr
      obtain ⟨c, hc⟩ := h.replyIssued cid hr
      exact ⟨c, hmono _ hc⟩
    · intro a cid hc
      obtain ⟨c, hc, ha⟩ := h.fromSpec a cid hc
      exact ⟨c, hmono _ hc, ha⟩
    · intro cid y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨c, ok, hx, hc, h1, h2⟩ := h.truthful cid y hy
        exact ⟨c, ok, hx, hmono _ hc, h1, h2⟩
      · simp at hy
  | accept i cid c evs hc hnp hnr hd =>
    have hci : (cid, c) ∈ sagaIssued G s.log := sagaIssued_mono G (h.known i) _ hc
    refine { h with valid := ?_, partNodup := ?_, disjoint := ?_, fromSpec := ?_, truthful := ?_ } <;> dsimp only
    · intro a'
      by_cases ha : a' = (route c).1
      · subst ha; rw [dupd_same, flat_append]; exact .snoc _ evs (h.valid _) hd
      · rw [dupd_ne _ _ ha]; exact h.valid a'
    · intro a'
      by_cases ha : a' = (route c).1
      · subst ha; rw [dupd_same, ids_append_some]
        exact nodup_append_single (h.partNodup _) hnp
      · rw [dupd_ne _ _ ha]; exact h.partNodup a'
    · intro a' cid' hc'
      by_cases ha : a' = (route c).1
      · subst ha; rw [dupd_same, ids_append_some] at hc'
        rcases List.mem_append.1 hc' with hc' | hc'
        · exact h.disjoint _ cid' hc'
        · simp at hc'; subst hc'; exact hnr
      · rw [dupd_ne _ _ ha] at hc'; exact h.disjoint a' cid' hc'
    · intro a' cid' hc'
      by_cases ha : a' = (route c).1
      · subst ha; rw [dupd_same, ids_append_some] at hc'
        rcases hc' with hc' | hc'
        · rcases List.mem_append.1 hc' with hc' | hc'
          · exact h.fromSpec _ cid' (.inl hc')
          · simp at hc'; subst hc'; exact ⟨c, hci, rfl⟩
        · exact h.fromSpec _ cid' (.inr hc')
      · rw [dupd_ne _ _ ha] at hc'; exact h.fromSpec a' cid' hc'
    · intro cid' x hx
      obtain ⟨c', ok, hx', hc', h1, h2⟩ := h.truthful cid' x hx
      refine ⟨c', ok, hx', hc', fun hok => ?_, h2⟩
      by_cases ha : (route c').1 = (route c).1
      · rw [ha, dupd_same, ids_append_some]; rw [← ha]; exact List.mem_append_left _ (h1 hok)
      · rw [dupd_ne _ _ ha]; exact h1 hok
  | refuse i cid c e hc hnp hnr hd =>
    have hci : (cid, c) ∈ sagaIssued G s.log := sagaIssued_mono G (h.known i) _ hc
    refine { h with refNodup := ?_, disjoint := ?_, fromSpec := ?_, truthful := ?_ } <;> dsimp only
    · intro a'
      by_cases ha : a' = (route c).1
      · subst ha; simp only [upd, if_true]
        exact nodup_append_single (h.refNodup _) hnr
      · simp only [upd, ha, if_false]; exact h.refNodup a'
    · intro a' cid' hc'
      by_cases ha : a' = (route c).1
      · subst ha; simp only [upd, if_true, List.mem_append, List.mem_singleton, not_or]
        exact ⟨h.disjoint _ cid' hc', fun heq => hnp (heq ▸ hc')⟩
      · simp only [upd, ha, if_false]; exact h.disjoint a' cid' hc'
    · intro a' cid' hc'
      by_cases ha : a' = (route c).1
      · subst ha; simp only [upd, if_true, List.mem_append, List.mem_singleton] at hc'
        rcases hc' with hc' | hc' | hc'
        · exact h.fromSpec _ cid' (.inl hc')
        · exact h.fromSpec _ cid' (.inr hc')
        · subst hc'; exact ⟨c, hci, rfl⟩
      · simp only [upd, ha, if_false] at hc'; exact h.fromSpec a' cid' hc'
    · intro cid' x hx
      obtain ⟨c', ok, hx', hc', h1, h2⟩ := h.truthful cid' x hx
      refine ⟨c', ok, hx', hc', h1, fun hok => ?_⟩
      by_cases ha : (route c').1 = (route c).1
      · simp only [upd, ha, if_true]; rw [← ha]; exact List.mem_append_left _ (h2 hok)
      · simp only [upd, ha, if_false]; exact h2 hok
  | recordReply i cid c ok hc hnew hlen hacc hrej =>
    have hpi : s.procs i = s.log := (h.known i).eq_of_length hlen
    rw [hpi] at hc
    have hrec := record_pending hreply h.reach h.pending h.replyIssued (.reply cid, mkReply c ok)
      (.inr ⟨cid, c, ok, rfl, hc, hnew⟩)
    have hmono := sagaIssued_mono G (List.prefix_append s.log [(InId.reply cid, mkReply c ok)])
    refine { h with known := ?_, inNodup := ?_, replyIssued := ?_, fromSpec := ?_, truthful := ?_,
                    reach := hrec.1, pending := hrec.2 }
    · intro j; by_cases hj : j = i
      · subst hj; simp [upd]
      · simp only [upd, hj, if_false]; exact (h.known j).trans (List.prefix_append _ _)
    · simp only [inIds, List.map_append, List.map_cons, List.map_nil]
      exact nodup_append_single h.inNodup hnew
    · intro cid' hr
      simp only [inIds, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton,
        InId.reply.injEq] at hr
      rcases hr with hr | rfl
      · obtain ⟨c', hc'⟩ := h.replyIssued cid' hr
        exact ⟨c', hmono _ hc'⟩
      · exact ⟨c, hmono _ hc⟩
    · intro a cid' hc'
      obtain ⟨c', hc', ha⟩ := h.fromSpec a cid' hc'
      exact ⟨c', hmono _ hc', ha⟩
    · intro cid' y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨c', ok', hx, hc', h1, h2⟩ := h.truthful cid' y hy
        exact ⟨c', ok', hx, hmono _ hc', h1, h2⟩
      · simp only [List.mem_singleton, Prod.mk.injEq, InId.reply.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        exact ⟨c, ok, rfl, hmono _ hc, hacc, hrej⟩

theorem sreachable_sinv (hreply : ∀ c ok, G.replyTo (mkReply c ok) = some (c, ok))
    {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) : SInv D G route mkReply s := by
  induction r with
  | init => exact sinv_init
  | step _ st ih => exact SStep.sinv hreply ih st

theorem SSteps.reachable {s t : SSys A F Pid In Ev} (r : SReachable D G route mkReply s)
    (st : SSteps D G route mkReply s t) : SReachable D G route mkReply t := by
  induction st with
  | refl => exact r
  | tail _ st ih => exact .step ih st

end Proofs

/-! ## The theorems -/

section Theorems
variable {D : (a : A) → DataDecider (S a) (C a) (E a) (Ev a)} {G : Saga SS In Cmd}
  {route : Cmd → (a : A) × C a} {mkReply : Cmd → Bool → In}
  (hreply : ∀ c ok, G.replyTo (mkReply c ok) = some (c, ok))
include hreply

/-- Every participant's stream is a valid history of its decider. -/
theorem saga_participant_valid {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) (a : A) :
    (D a).Valid (flat (s.part a)) :=
  (sreachable_sinv hreply r).valid a

/-- However the saga runs, every participant's invariants (those its `step`
preserves) hold for its stored events. -/
theorem saga_participant_safe {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) (a : A)
    (InvS : S a → Prop) (h0 : InvS (D a).initial)
    (pres : ∀ x c y, InvS x → (D a).step x c = .ok y → InvS y) :
    InvS ((D a).replay (flat (s.part a))) :=
  (D a).replay_safe InvS h0 pres (saga_participant_valid hreply r a)

/-- A saga command is applied at most once, refused at most once, and never
both, however often and by whichever runner it is re-sent, after whatever
crashes. -/
theorem saga_command_once {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) (a : A) :
    (ids (s.part a)).Nodup ∧ (s.refused a).Nodup ∧ ∀ cid, cid ∈ ids (s.part a) → cid ∉ s.refused a :=
  have h := sreachable_sinv hreply r
  ⟨h.partNodup a, h.refNodup a, h.disjoint a⟩

/-- Every saga command a participant applied or refused was issued by the
saga's `react` on the stored inputs, for that participant. -/
theorem saga_commands_from_spec {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) (a : A) (cid : CmdId)
    (h : cid ∈ ids (s.part a) ∨ cid ∈ s.refused a) :
    ∃ c, (cid, c) ∈ sagaIssued G s.log ∧ (route c).1 = a :=
  (sreachable_sinv hreply r).fromSpec a cid h

/-- Every input id is recorded at most once: a result, or a fact, moves the
saga at most once. -/
theorem saga_input_once {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) : (inIds s.log).Nodup :=
  (sreachable_sinv hreply r).inNodup

/-- A runner's copy is a prefix of the stored inputs. -/
theorem saga_known_prefix {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) (i : Pid) :
    s.procs i <+: s.log :=
  (sreachable_sinv hreply r).known i

/-- The state a runner acts on is the fold of `react` over a prefix of the
stored inputs; the commands it sends are among those the stored inputs
issued. -/
theorem saga_state_is_fold {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) (i : Pid) :
    ∃ L, L <+: s.log ∧ s.procs i = L ∧ (cfgOf G L).state = stateAfter G G.initial (L.map (·.2)) ∧
      ∀ e ∈ sagaIssued G L, e ∈ sagaIssued G s.log :=
  ⟨s.procs i, saga_known_prefix hreply r i, rfl, cfgOf_state G _,
    sagaIssued_mono G (saga_known_prefix hreply r i)⟩

/-- The stored inputs, fed in order, are a run of stage 1: the stored saga is
in a configuration of `Saga.Reachable`. -/
theorem saga_log_reachable {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) :
    G.Reachable (cfgOf G s.log) :=
  (sreachable_sinv hreply r).reach

/-- `saga.compensates` holds for the stored saga, however the runners ran. -/
theorem saga_compensates_stored (hc : G.Compensates) {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) :
    G.terminal (cfgOf G s.log).state = true → G.completed (cfgOf G s.log).state = false →
      ∀ c ∈ (cfgOf G s.log).accepted, ∀ k, G.compensation c = some k → k ∈ (cfgOf G s.log).issued :=
  hc _ (saga_log_reachable hreply r)

/-- A recorded result tells the truth, and keeps telling it: "accepted"
exactly when the participant recorded the command as applied, "refused"
exactly when it recorded it as refused. -/
theorem saga_replies_truthful {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) {cid : CmdId} {x : In}
    (hx : (InId.reply cid, x) ∈ s.log) :
    ∃ c ok, x = mkReply c ok ∧ (cid, c) ∈ sagaIssued G s.log ∧
      (ok = true ↔ cid ∈ ids (s.part (route c).1)) ∧ (ok = false ↔ cid ∈ s.refused (route c).1) := by
  have h := sreachable_sinv hreply r
  obtain ⟨c, ok, rfl, hc, h1, h2⟩ := h.truthful cid x hx
  refine ⟨c, ok, rfl, hc, ⟨h1, fun hm => ?_⟩, ⟨h2, fun hm => ?_⟩⟩
  · cases ok
    · exact absurd (h2 rfl) (h.disjoint _ cid hm)
    · rfl
  · cases ok
    · rfl
    · exact absurd hm (h.disjoint _ cid (h1 rfl))

end Theorems

/-! ## Catching up -/

section CatchUp
variable {D : (a : A) → DataDecider (S a) (C a) (E a) (Ev a)} {G : Saga SS In Cmd}
  {route : Cmd → (a : A) × C a} {mkReply : Cmd → Bool → In}

/-- One issued command: runner `i`, whose copy is the whole stream, sends it
(unless its participant recorded it already) and records its result (unless
it is recorded). Afterwards the copy is again the whole stream. -/
theorem catch_up_one (hreply : ∀ c ok, G.replyTo (mkReply c ok) = some (c, ok))
    {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) (i : Pid) (hi : s.procs i = s.log)
    {cid : CmdId} {c : Cmd} (hc : (cid, c) ∈ sagaIssued G s.log) :
    ∃ t, SSteps D G route mkReply s t ∧ t.procs i = t.log ∧ s.log <+: t.log ∧ InId.reply cid ∈ inIds t.log := by
  by_cases hrec : InId.reply cid ∈ inIds s.log
  · exact ⟨s, .refl s, hi, List.prefix_refl _, hrec⟩
  have hci : (cid, c) ∈ sagaIssued G (s.procs i) := hi ▸ hc
  have hlen : (s.procs i).length = s.log.length := by rw [hi]
  -- after the participant has decided: record the result
  have finish : ∀ u, SSteps D G route mkReply s u → u.log = s.log → u.procs i = s.log →
      (cid ∈ ids (u.part (route c).1) ∨ cid ∈ u.refused (route c).1) →
      ∃ t, SSteps D G route mkReply s t ∧ t.procs i = t.log ∧ s.log <+: t.log ∧ InId.reply cid ∈ inIds t.log := by
    intro u hu hul hui hdec
    have hu' : SReachable D G route mkReply u := SSteps.reachable r hu
    have hdis := (sreachable_sinv hreply hu').disjoint (route c).1 cid
    let ok : Bool := decide (cid ∈ ids (u.part (route c).1))
    have hacc : ok = true → cid ∈ ids (u.part (route c).1) := by simp [ok]
    have hrej : ok = false → cid ∈ u.refused (route c).1 := by
      intro h; simp only [ok, decide_eq_false_iff_not] at h; exact hdec.resolve_left h
    have step := SStep.recordReply (D := D) (mkReply := mkReply) u i cid c ok (by rw [hui]; exact hc) (by rw [hul]; exact hrec)
      (by rw [hui, hul]) hacc hrej
    refine ⟨_, .tail hu step, by simp [upd], ?_, ?_⟩
    · show s.log <+: u.log ++ _
      rw [hul]; exact List.prefix_append _ _
    · simp [inIds]
  by_cases hdone : cid ∈ ids (s.part (route c).1) ∨ cid ∈ s.refused (route c).1
  · exact finish s (.refl s) rfl hi hdone
  · rw [not_or] at hdone
    cases hd : (D (route c).1).decide ((D (route c).1).replay (flat (s.part (route c).1))) (route c).2 with
    | ok evs =>
      have st := SStep.accept (D := D) (mkReply := mkReply) s i cid c evs hci hdone.1 hdone.2 hd
      exact finish _ (.tail (.refl s) st) rfl hi (.inl (by simp [dupd_same, ids_append_some]))
    | error e =>
      have st := SStep.refuse (D := D) (mkReply := mkReply) s i cid c e hci hdone.1 hdone.2 hd
      exact finish _ (.tail (.refl s) st) rfl hi (.inr (by simp [upd]))

/-- Catching up: a runner that reads the saga's stream and then, undisturbed,
sends each issued command and records its result, leaves a result recorded
for every command the stored inputs had issued. Not liveness: the runner must
run, and recording results issues new commands. -/
theorem saga_catch_up (hreply : ∀ c ok, G.replyTo (mkReply c ok) = some (c, ok))
    {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s) (i : Pid) :
    ∃ t, SSteps D G route mkReply s t ∧ s.log <+: t.log ∧
      ∀ e ∈ sagaIssued G s.log, InId.reply e.1 ∈ inIds t.log := by
  let s₁ : SSys A F Pid In Ev := { s with procs := upd s.procs i s.log }
  have r₁ : SReachable D G route mkReply s₁ := .step r (.read s i)
  have hi₁ : s₁.procs i = s₁.log := by simp [s₁, upd]
  -- go through the issued commands in turn
  suffices key : ∀ (es : List (CmdId × Cmd)), (∀ e ∈ es, e ∈ sagaIssued G s.log) →
      ∃ t, SSteps D G route mkReply s₁ t ∧ t.procs i = t.log ∧ s.log <+: t.log ∧
        ∀ e ∈ es, InId.reply e.1 ∈ inIds t.log by
    obtain ⟨t, ht, -, hp, hall⟩ := key (sagaIssued G s.log) (fun e he => he)
    have hst : SSteps D G route mkReply s t := by
      clear hall hp
      induction ht with
      | refl => exact .tail (.refl s) (.read s i)
      | tail _ st ih => exact .tail ih st
    exact ⟨t, hst, hp, hall⟩
  intro es hes
  induction es with
  | nil => exact ⟨s₁, .refl s₁, hi₁, List.prefix_refl _, fun _ h => by simp at h⟩
  | cons e rest ih =>
    obtain ⟨t, ht, hti, hpre, hall⟩ := ih (fun e he => hes e (List.mem_cons_of_mem _ he))
    have rt := SSteps.reachable r₁ ht
    have he : (e.1, e.2) ∈ sagaIssued G t.log := sagaIssued_mono G hpre _ (hes e (by simp))
    obtain ⟨u, hu, hui, hpre', hrec⟩ := catch_up_one hreply rt i hti he
    have hjoin : SSteps D G route mkReply s₁ u := by
      clear hrec hpre' hui
      induction hu with
      | refl => exact ht
      | tail _ st ih => exact .tail ih st
    refine ⟨u, hjoin, hui, hpre.trans hpre', ?_⟩
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hrec
    · obtain ⟨rest', hr⟩ := hpre'
      have := hall e' he'
      rw [← hr]; simp only [inIds, List.map_append, List.mem_append]; exact .inl this

end CatchUp

end DomainC.Runtime

namespace DomainC.Runtime

/-- Why a participant records the refusal of a saga command: a refusal is not
stable. The same command, refused on one stream, is accepted after other
processes append. Without the record, a runner that reported "refused" can
be followed by a stale runner re-sending the command and having it applied:
the saga would compensate for a command that took effect. Here: a command
that needs a deposit first. -/
theorem refusal_not_stable :
    ∃ (D : DataDecider Nat Bool Unit Unit) (h h' : List Unit),
      D.Valid h ∧ D.decide (D.replay h) false = .error () ∧ D.Valid (h ++ h') ∧
      ∃ evs, D.decide (D.replay (h ++ h')) false = .ok evs := by
  -- `true` deposits; `false` needs a deposit
  let D : DataDecider Nat Bool Unit Unit :=
    ⟨0, fun s c => if c then .ok [()] else if s = 0 then .error () else .ok [()], fun s _ => s + 1⟩
  refine ⟨D, [], [()], .nil, rfl, ?_, [()], rfl⟩
  exact .snoc (h := []) true [()] .nil rfl

/-! ## The model as a function (ADR-0067, stage 3d)

`sexec` performs one action of the model of `DomainC.Model.SagaRuntime` when
its conditions hold, and does nothing otherwise, saying which. `sexec_sound`:
every result is an `SStep` or no change, so whatever `sexec` reaches is
`SReachable` (`sexecAll_reachable`) and the theorems of stage 2 hold on it.

The traces that the generated layers are compared with are runs of `sexec`
(`DomainC.SagaGen`), as ADR-0050 does for one aggregate.
-/

/-- An action of the model: another process appends to a participant, a
runner reads the saga's stream, crashes, records a fact, sends a command
(the participant accepts or refuses it, or answers what it recorded), or
records a result. -/
inductive SAction (A F Pid In Cmd : Type) (C : A → Type) where
  | other (a : A) (c : C a)
  | read (i : Pid)
  | crash (i : Pid)
  | recordFact (i : Pid) (f : F) (x : In)
  | send (i : Pid) (cid : CmdId) (c : Cmd)
  | recordReply (i : Pid) (cid : CmdId) (c : Cmd) (ok : Bool)

/-- What an action did. `accepted` / `refused`: for `send`, what the
participant recorded for the id (now, or before); for `other`, whether the
append was decided ok. `duplicate`: the input id was recorded already.
`conflict`: the runner's copy is not the whole stream. `skipped`: a condition
of the action does not hold (nothing happens). -/
inductive SOutcome where
  | done | accepted | refused | duplicate | conflict | skipped
  deriving DecidableEq, Repr

def SOutcome.name : SOutcome → String
  | .done => "done" | .accepted => "accepted" | .refused => "refused"
  | .duplicate => "duplicate" | .conflict => "conflict" | .skipped => "skipped"

variable {A F Pid SS In Cmd : Type} {S C E Ev : A → Type}
variable [DecidableEq A] [DecidableEq F] [DecidableEq Pid] [DecidableEq Cmd]

section
variable (D : (a : A) → DataDecider (S a) (C a) (E a) (Ev a)) (G : Saga SS In Cmd)
  (route : Cmd → (a : A) × C a) (mkReply : Cmd → Bool → In)

/-- One action, when its conditions hold (checked in the order the
generated stores check them: the id first, then the version). -/
def sexec (s : SSys A F Pid In Ev) : SAction A F Pid In Cmd C → SSys A F Pid In Ev × SOutcome
  | .other a c =>
    match (D a).decide ((D a).replay (flat (s.part a))) c with
    | .ok evs => ({ s with part := dupd s.part a (s.part a ++ [(none, evs)]) }, .accepted)
    | .error _ => (s, .refused)
  | .read i => ({ s with procs := upd s.procs i s.log }, .done)
  | .crash i => ({ s with procs := upd s.procs i [] }, .done)
  | .recordFact i f x =>
    if G.replyTo x = none then
      if InId.fact f ∈ inIds s.log then (s, .duplicate)
      else if (s.procs i).length = s.log.length then
        ({ s with log := s.log ++ [(.fact f, x)], procs := upd s.procs i (s.log ++ [(.fact f, x)]) }, .done)
      else (s, .conflict)
    else (s, .skipped)
  | .send i cid c =>
    if (cid, c) ∈ sagaIssued G (s.procs i) then
      if cid ∈ ids (s.part (route c).1) then (s, .accepted)
      else if cid ∈ s.refused (route c).1 then (s, .refused)
      else match (D (route c).1).decide ((D (route c).1).replay (flat (s.part (route c).1))) (route c).2 with
        | .ok evs => ({ s with part := dupd s.part (route c).1 (s.part (route c).1 ++ [(some cid, evs)]) }, .accepted)
        | .error _ => ({ s with refused := upd s.refused (route c).1 (s.refused (route c).1 ++ [cid]) }, .refused)
    else (s, .skipped)
  | .recordReply i cid c ok =>
    if (cid, c) ∈ sagaIssued G (s.procs i) ∧ (ok = true → cid ∈ ids (s.part (route c).1)) ∧
        (ok = false → cid ∈ s.refused (route c).1) then
      if InId.reply cid ∈ inIds s.log then (s, .duplicate)
      else if (s.procs i).length = s.log.length then
        ({ s with log := s.log ++ [(.reply cid, mkReply c ok)], procs := upd s.procs i (s.log ++ [(.reply cid, mkReply c ok)]) }, .done)
      else (s, .conflict)
    else (s, .skipped)

/-- `sexec` takes a step of the model, or changes nothing. -/
theorem sexec_sound (s : SSys A F Pid In Ev) (a : SAction A F Pid In Cmd C) :
    SStep D G route mkReply s (sexec D G route mkReply s a).1 ∨ (sexec D G route mkReply s a).1 = s := by
  cases a with
  | other a c =>
    dsimp only [sexec]
    split
    · next evs h => exact .inl (.other s a c evs h)
    · exact .inr rfl
  | read i => exact .inl (.read s i)
  | crash i => exact .inl (.crash s i)
  | recordFact i f x =>
    dsimp only [sexec]
    split
    · next hn =>
      split
      · exact .inr rfl
      · next hnew =>
        split
        · next hlen => exact .inl (.recordFact s i f x hn hnew hlen)
        · exact .inr rfl
    · exact .inr rfl
  | send i cid c =>
    dsimp only [sexec]
    split
    · next hc =>
      split
      · exact .inr rfl
      · next hnp =>
        split
        · exact .inr rfl
        · next hnr =>
          split
          · next evs hd => exact .inl (.accept s i cid c evs hc hnp hnr hd)
          · next e hd => exact .inl (.refuse s i cid c e hc hnp hnr hd)
    · exact .inr rfl
  | recordReply i cid c ok =>
    dsimp only [sexec]
    split
    · next h =>
      obtain ⟨hc, hacc, hrej⟩ := h
      split
      · exact .inr rfl
      · next hnew =>
        split
        · next hlen => exact .inl (.recordReply s i cid c ok hc hnew hlen hacc hrej)
        · exact .inr rfl
    · exact .inr rfl

/-- Actions in a row. -/
def sexecAll (s : SSys A F Pid In Ev) (as : List (SAction A F Pid In Cmd C)) : SSys A F Pid In Ev :=
  as.foldl (fun t a => (sexec D G route mkReply t a).1) s

/-- Whatever `sexec` reaches from a reachable state is reachable: the
theorems of stage 2 hold on every state of a trace. -/
theorem sexecAll_reachable {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s)
    (as : List (SAction A F Pid In Cmd C)) : SReachable D G route mkReply (sexecAll D G route mkReply s as) := by
  induction as generalizing s with
  | nil => exact r
  | cons a as ih =>
    simp only [sexecAll, List.foldl_cons]
    apply ih
    rcases sexec_sound D G route mkReply s a with h | h
    · exact .step r h
    · rw [h]; exact r

/-- One action from a reachable state reaches a reachable state. -/
theorem sexec_reachable {s : SSys A F Pid In Ev} (r : SReachable D G route mkReply s)
    (a : SAction A F Pid In Cmd C) : SReachable D G route mkReply (sexec D G route mkReply s a).1 := by
  rcases sexec_sound D G route mkReply s a with h | h
  · exact .step r h
  · rw [h]; exact r

/-- The issued commands whose result is not recorded, with their ids, in
the order they were issued: what a runner holding `L` sends next. -/
def pendingIds (G : Saga SS In Cmd) (L : List (InId F × In)) : List (CmdId × Cmd) :=
  (sagaIssued G L).filter (fun e => decide (InId.reply e.1 ∉ inIds L))

end

end DomainC.Runtime
