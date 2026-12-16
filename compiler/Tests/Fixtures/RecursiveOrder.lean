import Order
/-! Negative fixture: an entry whose pure logic is recursive. Lowering must
reject it with a positioned diagnostic (exit code 3). -/
namespace Test.RecursiveOrder
def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n
def ok (n : Nat) : Nat := n + 1
end Test.RecursiveOrder
