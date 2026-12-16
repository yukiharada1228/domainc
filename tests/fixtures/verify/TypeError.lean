import Account
/-! Fixture: an elaboration error outside any obligation (input error, exit 1). -/
namespace Test.TypeError
def broken : Nat := "not a nat"
def okValue : Nat := 1
theorem trivialOk : okValue = 1 := rfl
end Test.TypeError
