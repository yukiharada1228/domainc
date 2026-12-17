/-! #81: Nat division/remainder fixture for translation validation. -/
namespace DivModFix

/-- Prorated refund: price × remaining / period (period 0 ⇒ 0, as in Lean). -/
def prorate (price remaining period : Nat) : Nat := price * remaining / period

/-- Leftover yen after splitting `total` into `n` equal parts. -/
def leftover (total n : Nat) : Nat := total % n

end DivModFix
