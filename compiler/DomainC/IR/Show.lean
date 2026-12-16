import DomainC.IR.Expr
/-! Canonical textual rendering of IR values (used by tests and tools). -/
namespace DomainC.IR

def Ty.show : (τ : Ty) → τ.denote → String
  | .bool, b => toString b
  | .unit, _ => "()"
  | .nat, n => toString n
  | .int, i => toString i
  | .enum _ cs, i => (cs[i.val]?).getD "?"
  | .prod a b, (x, y) => s!"({a.show x}, {b.show y})"
  | .sum a _, .inl x => s!"inl {a.show x}"
  | .sum _ b, .inr y => s!"inr {b.show y}"
  | .option _, .none => "none"
  | .option a, .some x => s!"some {a.show x}"
  | .result _ a, .ok x => s!"ok {a.show x}"
  | .result e _, .error x => s!"error {e.show x}"

end DomainC.IR
