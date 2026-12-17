/-! #114: definitions calling validated helpers (lookups returning `Option`,
record updates, a fold calling `evolve`), for compositional translation
validation. A small version of the inventory example. -/
namespace HelperFix

structure Item where
  sku : Nat
  qty : Nat
  held : Nat
  deriving DecidableEq, Repr

structure St where
  items : List Item
  orders : List Nat
  deriving DecidableEq, Repr

inductive Ev where
  | added (sku q : Nat)
  | held (order sku q : Nat)
  deriving DecidableEq, Repr

def initial : St := { items := [], orders := [] }

def find (s : St) (sku : Nat) : Option Item := s.items.find? (fun i => i.sku = sku)

def get (s : St) (sku : Nat) : Item :=
  match find s sku with
  | none => ⟨sku, 0, 0⟩
  | some i => i

def put (s : St) (i : Item) : List Item :=
  if s.items.any (fun x => x.sku = i.sku) then s.items.map (fun x => if x.sku = i.sku then i else x)
  else s.items ++ [i]

/-- Guards use the helper's result; the order list is searched too. -/
def decide (s : St) (order sku q : Nat) : Except Bool (List Ev) :=
  if s.orders.any (fun o => o = order) then .error false
  else match find s sku with
    | none => .error true
    | some i => if i.held + q ≤ i.qty then .ok [.held order sku q] else .error true

def evolve (s : St) (e : Ev) : St :=
  match e with
  | .added sku q => let i := get s sku; { s with items := put s { i with qty := i.qty + q } }
  | .held o sku q => let i := get s sku; { items := put s { i with held := i.held + q }, orders := s.orders ++ [o] }

def replay (h : List Ev) : St := h.foldl (fun s e => evolve s e) initial

theorem get_initial (sku : Nat) : get initial sku = ⟨sku, 0, 0⟩ := rfl

end HelperFix
