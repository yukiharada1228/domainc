import DomainC.IR.Json
import DomainC.IR.Show
import DomainC.IR.Value
/-! Tests for the typed IR (D07). `#guard` runs at build time; theorems are
kernel-checked. -/
open DomainC.IR Lean

-- Saturating Nat subtraction is part of the semantics (kernel-checked).
theorem natSub_saturates : BinOp.natSub.eval (3 : Nat) 5 = 0 := rfl
theorem natSub_normal : BinOp.natSub.eval (5 : Nat) 3 = 2 := rfl

def big : Nat := 2^53 + 1   -- not representable as a JS number

/-- `fun (x : nat × nat) => if x.1 ≤ x.2 then ok (x.2 - x.1) else err ()` -/
def withdrawBody : UExpr :=
  .ite (.bin "nat.le" (.fst (.var 0)) (.snd (.var 0)))
    (.ok .unit (.bin "nat.sub" (.snd (.var 0)) (.fst (.var 0))))
    (.err .nat .unit)

def withdrawU : UDef := { id := "account.withdraw", param := .prod .nat .nat,
                          result := .result .unit .nat, body := withdrawBody }

/-- The same function, built directly as a typed term. -/
def withdrawT : Expr [.prod .nat .nat] (.result .unit .nat) :=
  .ite (.bin .natLe (.fst (.var .here)) (.snd (.var .here)))
    (.ok .unit (.bin .natSub (.snd (.var .here)) (.fst (.var .here))))
    (.err .nat .unit)

def runW (amt bal : Nat) : String :=
  match withdrawT.eval (.cons (amt, bal) .nil) with
  | .ok n => s!"ok {n}"
  | .error () => "error"

#guard (checkDef withdrawU).toBool
#guard runW 0 0 == "ok 0"
#guard runW 5 5 == "ok 0"
#guard runW 6 5 == "error"
#guard runW 1 big == s!"ok {2^53}"
-- Kernel-checked instances of the evaluator.
theorem withdraw_over : withdrawT.eval (.cons ((6 : Nat), (5 : Nat)) .nil) = .error () := rfl
theorem withdraw_exact : withdrawT.eval (.cons ((5 : Nat), (5 : Nat)) .nil) = .ok 0 := rfl
-- The typed term erases to exactly the untyped one.
#guard withdrawT.erase == withdrawBody

-- Ill-typed IR is rejected.
#guard !(check [] (.bin "nat.add" (.litNat 1) (.litBool true))).toBool
#guard !(check [] (.ite (.litNat 1) .unit .unit)).toBool
#guard !(check [] (.ite (.litBool true) .unit (.litNat 0))).toBool
#guard !(check [] (.var 0)).toBool
#guard !(check [] (.fst (.litNat 0))).toBool
#guard !(check [] (.enumLit (.enum "S" ["a"]) 1)).toBool
#guard (check [] (.bin "nat.div" (.litNat 1) (.litNat 1))).toBool     -- Nat division (#81)
#guard !(check [] (.bin "int.div" (.litInt 1) (.litInt 1))).toBool   -- Int division unsupported
#guard !(check [] (.bin "nat.div" (.litInt 1) (.litNat 1))).toBool   -- ill-typed division
#guard !(check [] (.callRef "f" (.litBool true))).toBool          -- unknown function
-- Call by reference into a definition table (#50).
def incU : UDef := { id := "m.inc", param := .nat, result := .nat, body := .bin "nat.add" (.var 0) (.litNat 1), export_ := false }
def twiceU : UDef := { id := "m.twice", param := .nat, result := .nat,
                       body := .callRef "m.inc" (.callRef "m.inc" (.var 0)) }
def natArg (k : Nat) : Json := Json.mkObj [("$nat", toString k)]
#guard match checkModule [incU, twiceU] with
  | .ok [_, d] => (d.evalJson (natArg 40)).toOption == some (natArg 42)
  | _ => false
#guard !(checkModule [twiceU, incU]).toBool                      -- callee must precede caller (acyclic)
#guard !(checkModule [incU, { twiceU with body := .callRef "m.inc" (.litBool true) }]).toBool  -- argument type
-- Diamond-shaped call graph: serialised size is linear in the number of definitions.
def mkNatU (id : String) (b : UExpr) : UDef := { id, param := .nat, result := .nat, body := b }
def dbl (k : Nat) : UExpr := .bin "nat.add" (.callRef s!"d.f{k}" (.var 0)) (.callRef s!"d.f{k}" (.var 0))
def chain : Nat → List UDef
  | 0 => [mkNatU "d.f0" (.var 0)]
  | k + 1 => chain k ++ [mkNatU s!"d.f{k+1}" (dbl k)]
#guard match checkModule (chain 40) with
  | .ok ds => (moduleToJson "diamond" (ds.map (·.erase))).compress.length < 40 * 400
  | .error _ => false
-- f40 evaluates 2^40 leaf calls conceptually; the IR itself stays small.
#guard match checkModule (chain 10) with
  | .ok ds => match ds.getLast? with
    | some d => (d.evalJson (natArg 1)).toOption == some (natArg 1024)
    | none => false
  | .error _ => false
#guard !(checkDef { withdrawU with result := .nat }).toBool
#guard !(checkDef { withdrawU with id := "Bad Id" }).toBool

-- Erasure round-trips through the checker and preserves evaluation.
#guard match checkDef withdrawU with
  | .ok d => d.erase.body == withdrawBody
  | .error _ => false

-- JSON round-trip, with re-type-checking on load.
def modJson : Json := moduleToJson "test.account" [withdrawU]
#guard match loadModule modJson with
  | .ok (n, [d]) => n == "test.account" && d.erase.body == withdrawBody
  | _ => false
#guard match loadModule (moduleToJson "m" [{ withdrawU with body := .litNat big }]) with
  | .error _ => true   -- wrong result type
  | .ok _ => false
-- Bigint literals survive JSON exactly (decimal strings).
#guard match UExpr.fromJson (UExpr.litNat big).toJson with
  | .ok (.litNat n) => n == big
  | _ => false
#guard match UExpr.fromJson (UExpr.litInt (-(big : Int))).toJson with
  | .ok (.litInt i) => i == -(big : Int)
  | _ => false

-- Malformed serialisations are rejected.
#guard !(parseNatStr "01").toBool
#guard !(parseNatStr "-1").toBool
#guard !(parseNatStr "1e3").toBool
#guard !(parseIntStr "-0").toBool
#guard !(loadModule (Json.mkObj [("irVersion", (1 : Nat)), ("module", "m"), ("defs", Json.arr #[])])).toBool
#guard match loadModule (moduleToJson "m" [incU, twiceU]) with
  | .ok (_, [a, b]) => !a.export_ && b.export_
  | _ => false
#guard !(loadModule (moduleToJson "m" [withdrawU, withdrawU])).toBool   -- duplicate id
#guard !(UExpr.fromJson (Json.mkObj [("k", "nat"), ("v", (5 : Nat))])).toBool  -- JSON number, not string
#guard !(UExpr.fromJson (Json.mkObj [("k", "loop")])).toBool

-- D20 lists
#guard (check [] (.cons (.litNat 1) (.nil .nat))).toBool
#guard !(check [] (.cons (.litNat 1) (.nil .bool))).toBool               -- element type
#guard !(check [] (.foldl (.var 0) (.litNat 0) (.litNat 3))).toBool      -- not a list
#guard !(check [] (.foldl (.litBool true) (.litNat 0) (.nil .nat))).toBool -- step type
#guard match check [.list .nat] (.foldl (.bin "nat.add" (.var 1) (.var 0)) (.litNat 0) (.var 0)) with
  | .ok ⟨.nat, e⟩ => Ty.show .nat (e.eval (.cons [1, 2, 9007199254740993] .nil)) == "9007199254740996"
  | _ => false
theorem foldl_sum_example :
    (Expr.foldl (.bin .natAdd (.var (.there .here)) (.var .here)) (.litNat 0) (.var .here) : Expr [.list .nat] .nat).eval
      (.cons [1, 2, 3] .nil) = 6 := rfl
