/-! #211: a domain imported by another one (Tally). -/
namespace Limits

def limit : Nat := 10

theorem limit_pos : 0 < limit := by decide

def clamp (n : Nat) : Nat := if n < limit then n else limit

end Limits
