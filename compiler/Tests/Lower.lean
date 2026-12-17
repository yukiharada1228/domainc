import DomainC.Frontend.Lower
import DomainC.IR.Show
/-! Tests for allow-list lowering (D08). Each check runs at build time and
fails the build on mismatch. -/
open Lean Meta DomainC.IR DomainC.Frontend

namespace LowerTest

inductive Color where | red | green | blue
  deriving DecidableEq, Repr

structure Acct where
  balance : Nat
  limit : Nat

def add3 (a b c : Nat) : Nat := a + b + c
def satSub (a b : Nat) : Nat := a - b
def withdraw (amt : Nat) (a : Acct) : Except Unit Acct :=
  if amt ≤ a.balance then .ok { a with balance := a.balance - amt } else .error ()
def isWarm (c : Color) : Bool := decide (c = .red) || c == .green
def sign (i : Int) : Int := if i < 0 then -1 else if i = 0 then 0 else 1
def withLet (n : Nat) : Nat := let m := n + 1; m * m
def useCall (n : Nat) : Nat := add3 n n 1
def optDefault (b : Bool) : Option Nat := if b then some 1 else none
def toInt (n : Nat) : Int := n - (3 : Int)
def big : Nat := 9007199254740993 + 1
def condT (b : Bool) : Nat := cond b 1 2
def unitV (_u : Unit) : Unit := ()

def lsum (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + x) 0
def llen (xs : List Bool) : Nat := xs.length
def lmk (a b : Int) : List Int := [a, b, a - b]
def lnamed (xs : List Nat) : Nat := xs.foldl Nat.add 0

-- negatives
def lappend (xs : List Nat) : List Nat := xs ++ xs
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
def viaMatch (o : Option Nat) : Nat := match o with | some n => n | none => 0
def implicitArg {n : Nat} (m : Nat) : Nat := n + m
universe u
def poly {α : Sort u} (a : α) : α := a
def ioDef (n : Nat) : IO Nat := pure n
def strDef (n : Nat) : String := toString n
partial def loop (n : Nat) : Nat := loop n
def divide (a b : Nat) : Nat := a / b
def remainder (a b : Nat) : Nat := a % b
def intDivide (a b : Int) : Int := a / b
def intMod (a b : Int) : Int := a % b
def higher (f : Nat → Nat) (n : Nat) : Nat := f n
def curried (n : Nat) : Nat → Nat := fun m => n + m
def pointFree : Nat → Nat := satSub 3
def callsFact (n : Nat) : Nat := fact n
def listy (n : Nat) : List Nat := [n]

end LowerTest

/-- Lower `n`, apply it to the untyped argument literal `arg`, evaluate. -/
def runLowered (n : Name) (arg : UExpr) : MetaM String := do
  match ← lowerDecls [n] with
  | .error d => throwError "lowering {n} failed: {d.render}"
  | .ok ds =>
    match checkIn ds [] (.callRef n.toString arg) with
    | .error m => throwError "applying {n}: {m}"
    | .ok ⟨τ, e⟩ => return τ.show (e.eval .nil)

def expectVal (n : Name) (arg : UExpr) (want : String) : MetaM Unit := do
  let got ← runLowered n arg
  unless got == want do throwError "{n}: expected {want}, got {got}"

def expectReject (n : Name) (fragment : String) : MetaM Unit := do
  match ← lowerDecl n with
  | .ok _ => throwError "{n}: expected rejection"
  | .error d =>
    unless (d.render.splitOn fragment).length > 1 do
      throwError "{n}: wrong diagnostic: {d.render}"
    unless d.line.isSome do throwError "{n}: diagnostic without position"

open LowerTest in
#eval show MetaM Unit from do
  let n (k : Nat) : UExpr := .litNat k
  expectVal ``add3 (.pair (n 1) (.pair (n 2) (n 3))) "6"
  expectVal ``satSub (.pair (n 3) (n 5)) "0"
  expectVal ``satSub (.pair (n 5) (n 3)) "2"
  let acct := Ty.named "LowerTest.Acct" ["balance", "limit"] (.prod .nat .nat)
  let a (b l : Nat) : UExpr := .wrap acct (.pair (n b) (n l))
  expectVal ``withdraw (.pair (n 3) (a 10 0)) "ok LowerTest.Acct (7, 0)"
  expectVal ``withdraw (.pair (n 10) (a 10 0)) "ok LowerTest.Acct (0, 0)"
  expectVal ``withdraw (.pair (n 11) (a 10 0)) "error ()"
  expectVal ``withdraw (.pair (n 0) (a 0 0)) "ok LowerTest.Acct (0, 0)"
  let color := Ty.enum "LowerTest.Color" ["red", "green", "blue"]
  expectVal ``isWarm (.enumLit color 0) "true"
  expectVal ``isWarm (.enumLit color 1) "true"
  expectVal ``isWarm (.enumLit color 2) "false"
  expectVal ``sign (.litInt (-5)) "-1"
  expectVal ``sign (.litInt 0) "0"
  expectVal ``sign (.litInt 7) "1"
  expectVal ``withLet (n 4) "25"
  expectVal ``useCall (n 2) "5"
  -- the callee is lowered once and referenced, not inlined
  match ← lowerDecls [``useCall] with
  | .ok ds => unless ds.map (·.id) == ["LowerTest.add3", "LowerTest.useCall"] && ds.map (·.export_) == [false, true] do
      throwError "unexpected definition table {ds.map (·.id)}"
  | .error d => throwError d.render
  expectVal ``optDefault (.litBool true) "some 1"
  expectVal ``optDefault (.litBool false) "none"
  expectVal ``toInt (n 1) "-2"
  expectVal ``big .unit "9007199254740994"
  expectVal ``condT (.litBool false) "2"
  expectVal ``unitV .unit "()"
  expectVal ``curried (.pair (n 2) (n 3)) "5"
  -- Lean's own evaluation agrees on the same inputs.
  unless (add3 1 2 3, satSub 3 5, sign (-5), withLet 4, big) == (6, 0, -1, 25, 9007199254740994) do
    throwError "Lean evaluation disagrees with expectations"
  expectVal ``lsum (.cons (n 1) (.cons (n 2) (.nil .nat))) "3"
  expectVal ``llen (.cons (.litBool true) (.nil .bool)) "1"
  expectVal ``lmk (.pair (.litInt 5) (.litInt 7)) "[5, 7, -2]"
  expectReject ``lnamed "allow-list"
  expectReject ``lappend "allow-list"
  expectReject ``fact "recursion is not supported"
  expectReject ``viaMatch "match expressions are not supported"
  expectReject ``implicitArg "implicit/instance parameter"
  expectReject ``poly "universe-polymorphic"
  expectReject ``ioDef "unsupported type"
  expectReject ``strDef "unsupported type"
  expectReject ``loop "not a definition"
  -- #81: Nat division/remainder are total like Lean (x / 0 = 0, x % 0 = x)
  expectVal ``divide (.pair (n 7) (n 2)) "3"
  expectVal ``divide (.pair (n 7) (n 0)) "0"
  expectVal ``remainder (.pair (n 7) (n 2)) "1"
  expectVal ``remainder (.pair (n 7) (n 0)) "7"
  unless (divide 7 2, divide 7 0, remainder 7 2, remainder 7 0) == (3, 0, 1, 7) do
    throwError "Lean evaluation disagrees with expectations (div/mod)"
  -- Int division (floor vs. truncation vs. Euclidean) is not supported
  expectReject ``intDivide "allow-list"
  expectReject ``intMod "allow-list"
  expectReject ``higher "unsupported type"
  expectReject ``pointFree "bind all"
  expectReject ``callsFact "recursion is not supported"
  expectVal ``listy (n 4) "[4]"   -- lists are supported since D20
