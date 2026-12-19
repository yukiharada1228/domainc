import DomainC.Model.DataDecider
/-! #83: a project-side domain whose safety theorem is `sorry`: the audit
must reject it exactly as for a registered entry. -/
namespace Bad
def f (n : Nat) : Nat := n + 1
theorem f_pos (n : Nat) : 0 < f n := sorry
end Bad
