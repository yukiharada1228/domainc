//go:build e2e

package e2e

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// ADR-0062: upcast validity. An account spec keeps its first version
// (Event, decideV1) and moves to EventV2, where a constructor is renamed
// (deposited -> credited) and the constructors are reordered; the upcast is
// proved compatible with the replay (upcasts) and, registered in
// upcast_validity, to turn every valid history of the first version into a
// valid history of the second (DomainC.DataDecider.upcast_valid). verify
// audits it as an obligation; without it, it warns; a theorem that cannot be
// proved (the second version refuses what the first accepted), one about
// something else, or one too many are refused.
func TestUpcastValidity(t *testing.T) {
	root := repoRoot(t)
	t.Setenv("DOMAINC_COMPILER_DIR", filepath.Join(root, "compiler"))
	type report struct {
		Obligations []struct {
			ID     string `json:"id"`
			Status string `json:"status"`
		} `json:"obligations"`
		Diagnostics []struct {
			Code     string `json:"code"`
			Severity string `json:"severity"`
		} `json:"diagnostics"`
	}
	verify := func(name, close, proof, validity string) (int, report, string) {
		ws := filepath.Join(t.TempDir(), name)
		os.MkdirAll(filepath.Join(ws, "spec"), 0o755)
		src := strings.NewReplacer("CLOSE", close, "PROOF", proof).Replace(upcastValiditySpec)
		os.WriteFile(filepath.Join(ws, "spec", "Acct.lean"), []byte(src), 0o644)
		os.WriteFile(filepath.Join(ws, "domainc.toml"), []byte(upcastValidityToml+validity), 0o644)
		t.Chdir(ws)
		code, out := runCLIHere(t, "verify", "--json")
		var r report
		if i := strings.Index(out, "{"); i >= 0 {
			json.Unmarshal([]byte(out[i:strings.LastIndex(out, "}")+1]), &r)
		}
		return code, r, out
	}
	status := func(r report, id string) string {
		for _, o := range r.Obligations {
			if o.ID == id {
				return o.Status
			}
		}
		return ""
	}
	has := func(r report, code string) bool {
		for _, d := range r.Diagnostics {
			if d.Code == code {
				return true
			}
		}
		return false
	}
	const accepts = ".ok [.closed]"

	// registered: the obligation and the generic theorems are proved, no warning
	code, r, out := verify("registered", accepts, upcastValidityProof, "upcast_validity = [\"Acct.upcast_valid\"]\n")
	for _, id := range []string{"schema.upcastValid.Acct.upcast_valid", "generic.dataDecider.upcast_valid", "generic.dataDecider.upcast_safe", "schema.upcast.Acct.upcast_compatible"} {
		if status(r, id) != "proved" {
			t.Errorf("registered: obligation %s is %q, want proved (exit %d)\n%s", id, status(r, id), code, out)
		}
	}
	if code != 0 || has(r, "W_UPCAST_VALIDITY_MISSING") {
		t.Errorf("registered: exit %d, diagnostics %v\n%s", code, r.Diagnostics, out)
	}

	// not registered: a warning, and verify still succeeds
	code, r, out = verify("unregistered", accepts, upcastValidityProof, "")
	if code != 0 || !has(r, "W_UPCAST_VALIDITY_MISSING") || status(r, "generic.dataDecider.upcast_valid") != "" {
		t.Errorf("unregistered: exit %d, want 0 with W_UPCAST_VALIDITY_MISSING and no upcast validity obligation; %v\n%s", code, r.Diagnostics, out)
	}

	// the second version refuses to close: the statement is false (the spec
	// proves its negation, upcast_valid_false), the theorem can only be
	// "proved" with sorry, and the audit refuses it
	code, r, out = verify("false", ".error .isClosed", upcastValidityFalseProof, "upcast_validity = [\"Acct.upcast_valid\"]\n")
	if code == 0 || status(r, "schema.upcastValid.Acct.upcast_valid") != "rejected" || !has(r, "E_PROOF_AXIOM") || has(r, "E_ELAB") {
		t.Errorf("a false upcast validity theorem: exit %d, obligation %q, %v; want it rejected (sorryAx)\n%s", code, status(r, "schema.upcastValid.Acct.upcast_valid"), r.Diagnostics, out)
	}

	// a theorem about something else (the compatibility of the replays)
	code, r, out = verify("unrelated", accepts, upcastValidityProof, "upcast_validity = [\"Acct.upcast_compatible\"]\n")
	if code == 0 || !has(r, "E_UNRELATED_STATEMENT") {
		t.Errorf("an unrelated upcast validity theorem: exit %d, %v; want E_UNRELATED_STATEMENT\n%s", code, r.Diagnostics, out)
	}

	// one theorem per upcast
	code, r, out = verify("count", accepts, upcastValidityProof, "upcast_validity = [\"Acct.upcast_valid\", \"Acct.upcast_valid\"]\n")
	if code == 0 || !has(r, "E_SCHEMA") {
		t.Errorf("two upcast validity theorems for one upcast: exit %d, %v; want E_SCHEMA\n%s", code, r.Diagnostics, out)
	}
}

const upcastValidityToml = `schema_version = 1
[project]
root = "."
entry = "Acct"
[compiler]
verification = "strict"
[trust]
run_project_lean = true
[[domain]]
name = "Acct"
module = "Acct"
source = "spec/Acct.lean"
data_decider = true
event_schemas = ["Acct.Event", "Acct.EventV2"]
upcasts = ["Acct.upcast_compatible"]
`

const upcastValidityProof = `theorem decide_upcast (s : State) (c : Command) (evs : List Event) (hd : decideV1 s c = .ok evs) :
    decide s c = .ok (evs.map upcast) := by
  revert hd
  unfold decideV1 decide
  cases s.closed <;> cases c.op <;> simp
  · by_cases h0 : c.amount = 0 <;> simp [h0] <;> (intro h; subst h; rfl)
  · by_cases h0 : c.amount = 0 <;> by_cases h1 : s.balance < c.amount <;> simp [h0, h1] <;> (intro h; subst h; rfl)
  · intro h; subst h; rfl

theorem upcast_valid (h : List Event) (hv : deciderV1.Valid h) : decider.Valid (h.map upcast) :=
  DataDecider.upcast_valid_of_commute deciderV1 decider upcast id rfl
    (fun s e => by cases e <;> rfl) (fun s c evs hd => decide_upcast s c evs hd) hv
`

const upcastValidityFalseProof = `-- the second version never emits a close, nor nothing
theorem decide_not_closed (s : State) (c : Command) (evs : List EventV2) (hd : decide s c = .ok evs) :
    evs ≠ [] ∧ evs ≠ [.closed] := by
  revert hd
  unfold decide
  cases s.closed <;> cases c.op <;> simp
  · by_cases h0 : c.amount = 0 <;> simp [h0] <;> (intro h; subst h; simp)
  · by_cases h0 : c.amount = 0 <;> by_cases h1 : s.balance < c.amount <;> simp [h0, h1] <;> (intro h; subst h; simp)

theorem valid_ne_closed (h : List EventV2) (hv : decider.Valid h) : h ≠ [.closed] := by
  induction hv with
  | nil => simp
  | @snoc h0 c evs hv' hd ih =>
    have ⟨hne, hnc⟩ := decide_not_closed _ c evs hd
    intro heq
    cases h0 with
    | nil => exact hnc (by simpa using heq)
    | cons x t => cases t <;> cases evs <;> simp_all

theorem upcast_valid_false : ¬ ∀ h, deciderV1.Valid h → decider.Valid (h.map upcast) := by
  intro hall
  have hv : deciderV1.Valid [.closed] := by
    have := DataDecider.Valid.snoc (D := deciderV1) { op := .close, amount := 0 } [.closed] .nil rfl
    simpa using this
  exact valid_ne_closed _ (hall _ hv) rfl

-- registered, but false (upcast_valid_false): only sorry "proves" it
theorem upcast_valid (h : List Event) (hv : deciderV1.Valid h) : decider.Valid (h.map upcast) := by
  sorry
`

const upcastValiditySpec = `import DomainC.Model.DataDecider
namespace Acct
open DomainC

structure State where
  balance : Nat
  closed : Bool
  deriving DecidableEq, Repr

inductive Op where | deposit | withdraw | close
  deriving DecidableEq, Repr

structure Command where
  op : Op
  amount : Nat
  deriving DecidableEq, Repr

inductive Event where
  | deposited (amount : Nat)
  | withdrew (amount : Nat)
  | closed
  deriving DecidableEq, Repr

inductive EventV2 where
  | withdrew (amount : Nat)
  | credited (amount : Nat)
  | closed
  deriving DecidableEq, Repr

def upcast (e : Event) : EventV2 :=
  match e with
  | .deposited a => .credited a
  | .withdrew a => .withdrew a
  | .closed => .closed

inductive Error where | zero | insufficient | isClosed
  deriving DecidableEq, Repr

def initial : State := { balance := 0, closed := false }

def decide (s : State) (c : Command) : Except Error (List EventV2) :=
  if s.closed then .error .isClosed
  else match c.op with
    | .deposit => if c.amount = 0 then .error .zero else .ok [.credited c.amount]
    | .withdraw => if c.amount = 0 then .error .zero else if s.balance < c.amount then .error .insufficient else .ok [.withdrew c.amount]
    | .close => CLOSE

def evolve (s : State) (e : EventV2) : State :=
  match e with
  | .credited a => { balance := s.balance + a, closed := s.closed }
  | .withdrew a => { balance := s.balance - a, closed := s.closed }
  | .closed => { balance := s.balance, closed := true }

def replay (h : List EventV2) : State := h.foldl (fun s e => evolve s e) initial

def decider : DataDecider State Command Error EventV2 := ⟨initial, decide, evolve⟩

-- the first version, kept as written then
def decideV1 (s : State) (c : Command) : Except Error (List Event) :=
  if s.closed then .error .isClosed
  else match c.op with
    | .deposit => if c.amount = 0 then .error .zero else .ok [.deposited c.amount]
    | .withdraw => if c.amount = 0 then .error .zero else if s.balance < c.amount then .error .insufficient else .ok [.withdrew c.amount]
    | .close => .ok [.closed]

def evolveV1 (s : State) (e : Event) : State :=
  match e with
  | .deposited a => { balance := s.balance + a, closed := s.closed }
  | .withdrew a => { balance := s.balance - a, closed := s.closed }
  | .closed => { balance := s.balance, closed := true }

def replayV1 (h : List Event) : State := h.foldl (fun s e => evolveV1 s e) initial

def deciderV1 : DataDecider State Command Error Event := ⟨initial, decideV1, evolveV1⟩

theorem upcast_compatible (h : List Event) : replay (h.map upcast) = replayV1 h := by
  have := DataDecider.upcast_replay deciderV1 decider upcast id rfl
    (fun s e => by cases e <;> rfl) h
  simpa [replay, replayV1, DataDecider.replay, DataDecider.evolveAll, decider, deciderV1] using this

PROOF
end Acct
`
