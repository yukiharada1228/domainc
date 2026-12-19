import DomainC.Model.DataDecider
/-! #134: a project-side domain whose proof is wrong: `verify` must report
the failing obligation and its unsolved goal. -/
namespace Broken
def g (n : Nat) : Nat := n + 1
theorem g_big (n : Nat) : 2 < g n := by
  simp [g]
end Broken
