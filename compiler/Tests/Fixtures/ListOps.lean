/-! #111: List.map / filter / any / all / find? / ++ (desugared to foldl),
for translation validation. -/
namespace ListOpsFix

structure Line where
  sku : Nat
  qty : Nat
  deriving DecidableEq, Repr

def bump (ls : List Line) (sku k : Nat) : List Line :=
  ls.map (fun l => if l.sku = sku then { l with qty := l.qty + k } else l)

def drop (ls : List Line) (sku : Nat) : List Line := ls.filter (fun l => l.sku ≠ sku)

def has (ls : List Line) (sku : Nat) : Bool := ls.any (fun l => l.sku = sku)

def allPositive (ls : List Line) : Bool := ls.all (fun l => 0 < l.qty)

def lookup (ls : List Line) (sku : Nat) : Option Line := ls.find? (fun l => l.sku = sku)

def add (ls : List Line) (l : Line) : List Line := ls ++ [l]

def qtys (ns : List Nat) : List Nat := ns.map (fun n => n * 2)

theorem has_add (ls : List Line) (l : Line) : has (add ls l) l.sku = true := by
  simp [has, add]

end ListOpsFix
