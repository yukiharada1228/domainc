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

-- #82: variants (constructors with data) and pattern matching
inductive Ev where
  | charged (amount : Nat)
  | refunded (amount : Nat) (day : Nat)
  | cancelled
  deriving DecidableEq, Repr

def amt (e : Ev) : Nat := match e with
  | .charged a => a
  | .refunded a _ => a
  | .cancelled => 0
def mkRefund (a d : Nat) : Ev := .refunded a d
def isCharge (e : Ev) : Bool := match e with
  | .charged _ => true
  | _ => false
def viaCases (e : Ev) : Nat := Ev.casesOn (motive := fun _ => Nat) e (fun a => a + 1) (fun a d => a + d) 7
def colorNum (c : Color) : Nat := match c with
  | .red => 1
  | .green => 2
  | .blue => 3
def acctSum (a : Acct) : Nat := match a with
  | ⟨b, l⟩ => b + l
def totalCharged (es : List Ev) : Nat := es.foldl (fun t e => match e with | .charged a => t + a | _ => t) 0
-- review: an anonymous field's fallback name must not clash with a real one
inductive Clash where
  | c (f1 : Nat) (_ : Nat)
  | d
def mkClash (a b : Nat) : Clash := .c a b
def clashSum (x : Clash) : Nat := match x with
  | .c a b => a + b
  | .d => 0
def natMatch (n : Nat) : Nat := match n with
  | 0 => 1
  | _ + 1 => 2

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
  -- #111: `++` is desugared to foldl
  expectVal ``lappend (.cons (n 1) (.cons (n 2) (.nil .nat))) "[1, 2, 1, 2]"
  expectReject ``fact "recursion is not supported"
  -- #82: pattern matching on Option is still rejected (Option.casesOn is not a user type)
  expectReject ``viaMatch "pattern matching on 'Option' is not supported"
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
  -- #82: variants and pattern matching
  let evTy ← match ← lowerDecls [``mkRefund] with
    | .ok ds => match ds.getLast? with
      | some d => pure d.result
      | none => throwError "no definitions"
    | .error d => throwError d.render
  unless evTy.isVariant do throwError "Ev should lower to a variant, got {repr evTy}"
  expectVal ``mkRefund (.pair (n 5) (n 9)) "LowerTest.Ev inr inl LowerTest.Ev.refunded (5, 9)"
  match ← lowerDecls [``amt, ``isCharge, ``viaCases, ``totalCharged] with
  | .error d => throwError d.render
  | .ok _ => pure ()
  let some alts := (match evTy with | .named _ cs t => t.alternatives cs.length | _ => none) | throwError "alts"
  let charged (k : Nat) : UExpr := .wrap evTy (.inl (.sum alts[1]! alts[2]!) (.wrap alts[0]! (n k)))
  let refunded (a d : Nat) : UExpr := .wrap evTy (.inr alts[0]! (.inl alts[2]! (.wrap alts[1]! (.pair (n a) (n d)))))
  let cancelled : UExpr := .wrap evTy (.inr alts[0]! (.inr alts[1]! (.wrap alts[2]! .unit)))
  expectVal ``amt (charged 4) "4"
  expectVal ``amt (refunded 6 2) "6"
  expectVal ``amt cancelled "0"
  expectVal ``isCharge (charged 0) "true"
  expectVal ``isCharge (refunded 1 1) "false"
  expectVal ``isCharge cancelled "false"
  expectVal ``viaCases (charged 4) "5"
  expectVal ``viaCases (refunded 6 2) "8"
  expectVal ``viaCases cancelled "7"
  expectVal ``totalCharged (.cons (charged 3) (.cons cancelled (.cons (charged 4) (.cons (refunded 9 1) (.nil evTy))))) "7"
  expectVal ``colorNum (.enumLit color 2) "3"
  expectVal ``acctSum (a 4 5) "9"
  unless (amt (.charged 4), amt (.refunded 6 2), amt .cancelled, viaCases .cancelled, colorNum .blue) == (4, 6, 0, 7, 3) do
    throwError "Lean evaluation disagrees with expectations (variants)"
  expectReject ``natMatch "pattern matching on 'Nat' is not supported"
  match ← lowerDecls [``mkClash, ``clashSum] with
  | .error d => throwError d.render
  | .ok _ => pure ()
