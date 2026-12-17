import DomainC.IR.Ty
/-!
# Intrinsically typed IR expressions

`Expr Γ τ` can only represent well-typed terms. Operations and their types
are defined once, in `Op`. Calls are to closed unary function bodies embedded
in the term, so the call graph is non-recursive by construction (plan §6).
Excluded on purpose: division/remainder (plan §9), floats, IO, partiality.
-/
namespace DomainC.IR

/-- de Bruijn variable: a proof that `τ` is in `Γ`. -/
inductive Var : Ctx → Ty → Type where
  | here {Γ τ} : Var (τ :: Γ) τ
  | there {Γ τ σ} : Var Γ τ → Var (σ :: Γ) τ
  deriving DecidableEq, Repr

/-- Primitive binary operations with their types. -/
inductive BinOp : Ty → Ty → Ty → Type where
  | natAdd : BinOp .nat .nat .nat
  /-- Lean `Nat` subtraction: saturating at 0. -/
  | natSub : BinOp .nat .nat .nat
  | natMul : BinOp .nat .nat .nat
  /-- Lean `Nat` division: truncating, total (`x / 0 = 0`). -/
  | natDiv : BinOp .nat .nat .nat
  /-- Lean `Nat` remainder: total (`x % 0 = x`). -/
  | natMod : BinOp .nat .nat .nat
  | natEq : BinOp .nat .nat .bool
  | natLt : BinOp .nat .nat .bool
  | natLe : BinOp .nat .nat .bool
  | intAdd : BinOp .int .int .int
  | intSub : BinOp .int .int .int
  | intMul : BinOp .int .int .int
  | intEq : BinOp .int .int .bool
  | intLt : BinOp .int .int .bool
  | intLe : BinOp .int .int .bool
  | and : BinOp .bool .bool .bool
  | or : BinOp .bool .bool .bool
  | boolEq : BinOp .bool .bool .bool
  deriving DecidableEq, Repr

inductive UnOp : Ty → Ty → Type where
  | not : UnOp .bool .bool
  | intNeg : UnOp .int .int
  | natToInt : UnOp .nat .int
  deriving DecidableEq, Repr

def BinOp.eval {a b c : Ty} : BinOp a b c → a.denote → b.denote → c.denote
  | .natAdd, x, y => x + y
  | .natSub, x, y => x - y
  | .natMul, x, y => x * y
  | .natDiv, x, y => x / y
  | .natMod, x, y => x % y
  | .natEq, x, y => decide (x = y)
  | .natLt, x, y => decide (x < y)
  | .natLe, x, y => decide (x ≤ y)
  | .intAdd, x, y => x + y
  | .intSub, x, y => x - y
  | .intMul, x, y => x * y
  | .intEq, x, y => decide (x = y)
  | .intLt, x, y => decide (x < y)
  | .intLe, x, y => decide (x ≤ y)
  | .and, x, y => x && y
  | .or, x, y => x || y
  | .boolEq, x, y => x == y

def UnOp.eval {a b : Ty} : UnOp a b → a.denote → b.denote
  | .not, x => !x
  | .intNeg, x => -x
  | .natToInt, x => Int.ofNat x

inductive Expr : Ctx → Ty → Type where
  | var {Γ τ} : Var Γ τ → Expr Γ τ
  | litBool {Γ} : Bool → Expr Γ .bool
  | litNat {Γ} : Nat → Expr Γ .nat
  | litInt {Γ} : Int → Expr Γ .int
  | unit {Γ} : Expr Γ .unit
  | enumLit {Γ n cs} : Fin cs.length → Expr Γ (.enum n cs)
  | enumEq {Γ n cs} : Expr Γ (.enum n cs) → Expr Γ (.enum n cs) → Expr Γ .bool
  | let_ {Γ σ τ} : Expr Γ σ → Expr (σ :: Γ) τ → Expr Γ τ
  | ite {Γ τ} : Expr Γ .bool → Expr Γ τ → Expr Γ τ → Expr Γ τ
  | bin {Γ a b c} : BinOp a b c → Expr Γ a → Expr Γ b → Expr Γ c
  | un {Γ a b} : UnOp a b → Expr Γ a → Expr Γ b
  | pair {Γ a b} : Expr Γ a → Expr Γ b → Expr Γ (.prod a b)
  | fst {Γ a b} : Expr Γ (.prod a b) → Expr Γ a
  | snd {Γ a b} : Expr Γ (.prod a b) → Expr Γ b
  | inl {Γ a} (b : Ty) : Expr Γ a → Expr Γ (.sum a b)
  | inr {Γ b} (a : Ty) : Expr Γ b → Expr Γ (.sum a b)
  | caseSum {Γ a b τ} : Expr Γ (.sum a b) → Expr (a :: Γ) τ → Expr (b :: Γ) τ → Expr Γ τ
  | none {Γ} (a : Ty) : Expr Γ (.option a)
  | some {Γ a} : Expr Γ a → Expr Γ (.option a)
  | caseOption {Γ a τ} : Expr Γ (.option a) → Expr Γ τ → Expr (a :: Γ) τ → Expr Γ τ
  | ok {Γ a} (e : Ty) : Expr Γ a → Expr Γ (.result e a)
  | err {Γ e} (a : Ty) : Expr Γ e → Expr Γ (.result e a)
  | caseResult {Γ e a τ} : Expr Γ (.result e a) → Expr (e :: Γ) τ → Expr (a :: Γ) τ → Expr Γ τ
  /-- Enter / leave a nominal record type (no runtime effect, #49). -/
  | wrap {Γ n fs t} : Expr Γ t → Expr Γ (.named n fs t)
  | unwrap {Γ n fs t} : Expr Γ (.named n fs t) → Expr Γ t
  /-- Lists (D20). `foldl step init xs` is the only list eliminator: the
  recursion is structural, so evaluation stays total. In `step`, variable 0
  is the element and variable 1 the accumulator. -/
  | nil {Γ} (a : Ty) : Expr Γ (.list a)
  | cons {Γ a} : Expr Γ a → Expr Γ (.list a) → Expr Γ (.list a)
  | foldl {Γ a b} : Expr (a :: b :: Γ) b → Expr Γ b → Expr Γ (.list a) → Expr Γ b
  /-- Static call of a named closed unary function body. -/
  | call {Γ σ ρ} (name : String) : Expr [σ] ρ → Expr Γ σ → Expr Γ ρ

/-- Runtime environments matching a context. -/
inductive Env : Ctx → Type where
  | nil : Env []
  | cons {τ Γ} : τ.denote → Env Γ → Env (τ :: Γ)

def Env.get {Γ : Ctx} {τ : Ty} : Env Γ → Var Γ τ → τ.denote
  | .cons v _, .here => v
  | .cons _ ρ, .there x => ρ.get x

/-- The IR evaluator: the reference semantics (plan §9.1 step 1). Total and
structural, hence no fuel and no partiality. -/
def Expr.eval {Γ : Ctx} {τ : Ty} : Expr Γ τ → Env Γ → τ.denote
  | .var x, ρ => ρ.get x
  | .litBool b, _ => b
  | .litNat n, _ => n
  | .litInt i, _ => i
  | .unit, _ => ()
  | .enumLit i, _ => i
  | .enumEq x y, ρ => decide (x.eval ρ = y.eval ρ)
  | .let_ e b, ρ => b.eval (.cons (e.eval ρ) ρ)
  | .ite c t f, ρ => if c.eval ρ then t.eval ρ else f.eval ρ
  | .bin op x y, ρ => op.eval (x.eval ρ) (y.eval ρ)
  | .un op x, ρ => op.eval (x.eval ρ)
  | .pair x y, ρ => (x.eval ρ, y.eval ρ)
  | .fst p, ρ => (p.eval ρ).1
  | .snd p, ρ => (p.eval ρ).2
  | .inl _ x, ρ => .inl (x.eval ρ)
  | .inr _ x, ρ => .inr (x.eval ρ)
  | .caseSum s l r, ρ => match s.eval ρ with
    | .inl v => l.eval (.cons v ρ)
    | .inr v => r.eval (.cons v ρ)
  | .none _, _ => Option.none
  | .some x, ρ => Option.some (x.eval ρ)
  | .caseOption o n s, ρ => match o.eval ρ with
    | Option.none => n.eval ρ
    | Option.some v => s.eval (.cons v ρ)
  | .ok _ x, ρ => Except.ok (x.eval ρ)
  | .err _ x, ρ => Except.error (x.eval ρ)
  | .caseResult r e a, ρ => match r.eval ρ with
    | .error v => e.eval (.cons v ρ)
    | .ok v => a.eval (.cons v ρ)
  | .nil _, _ => []
  | .cons x xs, ρ => x.eval ρ :: xs.eval ρ
  | .foldl step init xs, ρ => (xs.eval ρ).foldl (fun acc x => step.eval (.cons x (.cons acc ρ))) (init.eval ρ)
  | .wrap x, ρ => x.eval ρ
  | .unwrap x, ρ => x.eval ρ
  | .call _ body arg, ρ => body.eval (.cons (arg.eval ρ) .nil)

end DomainC.IR
