package app

import (
	"math/big"
	"testing"

	"approvalapp/approval"
)

func n(x int64) *big.Int { return big.NewInt(x) }

func submit(id, applicant, amount int64) approval.Command {
	return approval.CommandSubmit{Id: n(id), Applicant: n(applicant), Amount: n(amount)}
}
func approve(id, approver int64) approval.Command {
	return approval.CommandApprove{Id: n(id), Approver: n(approver)}
}
func sendBack(id int64) approval.Command { return approval.CommandSendBack{Id: n(id)} }
func resubmit(id, amount int64) approval.Command {
	return approval.CommandResubmit{Id: n(id), Amount: n(amount)}
}
func withdraw(id int64) approval.Command { return approval.CommandWithdraw{Id: n(id)} }
func finalize(id int64) approval.Command { return approval.CommandFinalize{Id: n(id)} }

func must(t *testing.T, s *Service, c approval.Command) Outcome {
	t.Helper()
	o, err := s.Handle("sales", c)
	if err != nil {
		t.Fatal(err)
	}
	if !o.OK {
		t.Fatalf("%#v refused: %s", c, o.Err)
	}
	return o
}

func refused(t *testing.T, s *Service, c approval.Command, want approval.Error) {
	t.Helper()
	o, err := s.Handle("sales", c)
	if err != nil {
		t.Fatal(err)
	}
	if o.OK || o.Err != want {
		t.Fatalf("%#v: got ok=%v err=%q, want %q", c, o.OK, o.Err, want)
	}
}

func find(s approval.State, id int64) *approval.Request {
	for i := range s.Requests {
		if s.Requests[i].Id.Cmp(n(id)) == 0 {
			return &s.Requests[i]
		}
	}
	return nil
}

func TestSmallExpenseNeedsOneApproval(t *testing.T) {
	s := NewService()
	must(t, s, submit(1, 10, 99999))
	refused(t, s, finalize(1), approval.ErrorInsufficientApprovals)
	o := must(t, s, approve(1, 20))
	if len(o.Events) != 1 {
		t.Fatalf("events: %#v", o.Events)
	}
	if e, ok := o.Events[0].(approval.EventApproved); !ok || e.Id.Cmp(n(1)) != 0 || e.Approver.Cmp(n(20)) != 0 {
		t.Fatalf("approved event: %#v", o.Events[0])
	}
	must(t, s, finalize(1))
	if r := find(s.State("sales"), 1); r == nil || r.Status != approval.StatusFinalized {
		t.Fatalf("status: %#v", r)
	}
}

func TestLargeExpenseNeedsTwoApprovers(t *testing.T) {
	s := NewService()
	must(t, s, submit(1, 10, 100000))
	refused(t, s, approve(1, 10), approval.ErrorSelfApproval)
	must(t, s, approve(1, 20))
	refused(t, s, approve(1, 20), approval.ErrorAlreadyApproved)
	refused(t, s, finalize(1), approval.ErrorInsufficientApprovals)
	must(t, s, approve(1, 30))
	must(t, s, finalize(1))
}

func TestSendBackVoidsApprovals(t *testing.T) {
	s := NewService()
	must(t, s, submit(1, 10, 150000))
	must(t, s, approve(1, 20))
	must(t, s, approve(1, 30))
	must(t, s, sendBack(1))
	if r := find(s.State("sales"), 1); len(r.Approvals) != 0 || r.Status != approval.StatusReturned {
		t.Fatalf("after send back: %#v", r)
	}
	refused(t, s, approve(1, 40), approval.ErrorNotPending)
	refused(t, s, finalize(1), approval.ErrorNotPending)
	refused(t, s, resubmit(1, 0), approval.ErrorBadAmount)
	must(t, s, resubmit(1, 50000))
	refused(t, s, resubmit(1, 50000), approval.ErrorNotReturned)
	must(t, s, approve(1, 20))
	must(t, s, finalize(1))
}

func TestClosedRequests(t *testing.T) {
	s := NewService()
	must(t, s, submit(1, 10, 10))
	must(t, s, approve(1, 20))
	must(t, s, finalize(1))
	for _, c := range []approval.Command{submit(1, 11, 5), approve(1, 30), sendBack(1), resubmit(1, 5), withdraw(1), finalize(1)} {
		if o, _ := s.Handle("sales", c); o.OK {
			t.Fatalf("finalized request accepted %#v", c)
		}
	}
	must(t, s, submit(2, 10, 10))
	must(t, s, withdraw(2))
	refused(t, s, withdraw(2), approval.ErrorClosed)
	refused(t, s, approve(9, 20), approval.ErrorUnknownRequest)
	refused(t, s, submit(3, 10, 0), approval.ErrorBadAmount)
}

func TestConcurrentWritersAreDetected(t *testing.T) {
	s := NewService()
	must(t, s, submit(1, 10, 10))
	_, v := s.Store.Load("sales")
	if _, err := s.Store.Append("sales", v-1, nil); err == nil {
		t.Fatal("stale version accepted")
	}
}
