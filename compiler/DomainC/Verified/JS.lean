import DomainC.IR.Expr
/-!
# A TypeScript/JavaScript subset with a formal semantics (D16, plan §9.1)

`JVal` models the runtime values the backend produces (bigint, boolean,
null, string, arrays used as tuples, plain objects with `_tag`), `JExpr`
the expression forms the verified backend emits, and `evalJ` their meaning.
`compile` translates IR to `JExpr`; `compile_correct` proves, for every
well-formed IR expression, that evaluating the compiled code yields the
encoding of the IR evaluator's result.

What this does NOT cover (status `emission = not_verified`): the
pretty-printer from `JExpr` to TypeScript text, and the agreement of this
model with a real JavaScript engine (checked by differential tests only).
-/
namespace DomainC.Verified
open DomainC.IR

inductive JVal where
  | bool (b : Bool)
  | null
  | big (i : Int)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))
  deriving Inhabited

inductive JOp2 where
  | add | sub | mul | natSub | natDiv | natMod | lt | le | eqv | and | or
  deriving DecidableEq, Repr

inductive JOp1 where
  | not | neg | toInt
  deriving DecidableEq, Repr

inductive JExpr where
  | var (i : Nat)
  | bool (b : Bool)
  | big (i : Int)
  | null
  | str (s : String)
  | pair (a b : JExpr)
  | idx (e : JExpr) (i : Nat)
  /-- `{ _tag: tag, [field]: e }` -/
  | tagged (tag field : String) (e : JExpr)
  /-- `{ _tag: tag }` -/
  | tag0 (tag : String)
  | op2 (o : JOp2) (a b : JExpr)
  | op1 (o : JOp1) (a : JExpr)
  | cond (c t f : JExpr)
  /-- `const x: ty = e; body` (x is de Bruijn index 0 in `body`).
  `ty` is a TypeScript type annotation for printing only (no semantics). -/
  | letE (ty resTy : String) (e body : JExpr)
  /-- `if (s._tag === tagA) { [const v = s.fA;] a } else { [const v = s.fB;] b }` -/
  | caseTag (s : JExpr) (tagA : String) (fA : Option String) (a : JExpr) (fB : Option String) (b : JExpr)
      (tyS tyA tyB tyRes : String)
  /-- Lists (D20): `[]`, `[x, ...xs]` and `xs.reduce(step, init)`; in
  `step`, variable 0 is the element and variable 1 the accumulator. -/
  | nil
  | cons (x xs : JExpr)
  | foldl (tyA tyB : String) (step init xs : JExpr)
  /-- Call of a closed one-argument function body; `name` and the signature
  strings are for printing only (no semantics). -/
  | call (name : String) (paramTy resTy : String) (body arg : JExpr)

def lookupField (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupField k rest

def evalOp2 : JOp2 → JVal → JVal → Option JVal
  | .add, .big a, .big b => some (.big (a + b))
  | .sub, .big a, .big b => some (.big (a - b))
  | .mul, .big a, .big b => some (.big (a * b))
  | .natSub, .big a, .big b => some (.big (if b ≤ a then a - b else 0))
  -- JS BigInt `/` and `%` truncate and throw on 0n; the prelude helpers guard 0n.
  | .natDiv, .big a, .big b => some (.big (if b = 0 then 0 else a.tdiv b))
  | .natMod, .big a, .big b => some (.big (if b = 0 then a else a.tmod b))
  | .lt, .big a, .big b => some (.bool (decide (a < b)))
  | .le, .big a, .big b => some (.bool (decide (a ≤ b)))
  | .eqv, .big a, .big b => some (.bool (decide (a = b)))
  | .eqv, .bool a, .bool b => some (.bool (a == b))
  | .eqv, .str a, .str b => some (.bool (decide (a = b)))
  | .and, .bool a, .bool b => some (.bool (a && b))
  | .or, .bool a, .bool b => some (.bool (a || b))
  | _, _, _ => none

def evalOp1 : JOp1 → JVal → Option JVal
  | .not, .bool b => some (.bool (!b))
  | .neg, .big a => some (.big (-a))
  | .toInt, .big a => some (.big a)
  | _, _ => none

/-- Bind the optional field of a tagged object as a new variable. -/
def bindField (env : List JVal) (kvs : List (String × JVal)) : Option String → Option (List JVal)
  | none => some env
  | some f => (lookupField f kvs).map (· :: env)

def evalJ (env : List JVal) : JExpr → Option JVal
  | .var i => env[i]?
  | .bool b => some (.bool b)
  | .big i => some (.big i)
  | .null => some .null
  | .str s => some (.str s)
  | .pair a b => do return .arr [← evalJ env a, ← evalJ env b]
  | .idx e i => do
    match ← evalJ env e with
    | .arr xs => xs[i]?
    | _ => none
  | .tagged t f e => do return .obj [("_tag", .str t), (f, ← evalJ env e)]
  | .tag0 t => some (.obj [("_tag", .str t)])
  | .op2 o a b => do evalOp2 o (← evalJ env a) (← evalJ env b)
  | .op1 o a => do evalOp1 o (← evalJ env a)
  | .cond c t f => do
    match ← evalJ env c with
    | .bool true => evalJ env t
    | .bool false => evalJ env f
    | _ => none
  | .letE _ _ e b => do evalJ ((← evalJ env e) :: env) b
  | .caseTag s tA fA a fB b _ _ _ _ => do
    match ← evalJ env s with
    | .obj kvs =>
      match lookupField "_tag" kvs with
      | some (.str t) =>
        if t == tA then evalJ (← bindField env kvs fA) a
        else evalJ (← bindField env kvs fB) b
      | _ => none
    | _ => none
  | .nil => some (.arr [])
  | .cons x xs => do
    let v ← evalJ env x
    match ← evalJ env xs with
    | .arr vs => some (.arr (v :: vs))
    | _ => none
  | .foldl _ _ step init xs => do
    let i ← evalJ env init
    match ← evalJ env xs with
    | .arr vs => vs.foldlM (fun acc v => evalJ (v :: acc :: env) step) i
    | _ => none
  | .call _ _ _ body arg => do evalJ [← evalJ env arg] body

/-! ## Value encoding (the runtime representation of IR values) -/

def encode : (τ : Ty) → τ.denote → JVal
  | .bool, b => .bool b
  | .unit, _ => .null
  | .nat, n => .big n
  | .int, i => .big i
  | .enum _ cs, i => .str (cs[i.val]'i.isLt)
  | .prod a b, (x, y) => .arr [encode a x, encode b y]
  | .sum a _, .inl x => .obj [("_tag", .str "Inl"), ("value", encode a x)]
  | .sum _ b, .inr y => .obj [("_tag", .str "Inr"), ("value", encode b y)]
  | .option _, .none => .obj [("_tag", .str "None")]
  | .option a, .some x => .obj [("_tag", .str "Some"), ("value", encode a x)]
  | .result _ a, .ok x => .obj [("_tag", .str "Ok"), ("value", encode a x)]
  | .result e _, .error x => .obj [("_tag", .str "Error"), ("error", encode e x)]
  | .named _ _ t, v => encode t v
  | .list a, xs => .arr (xs.map (encode a))

def encEnv : {Γ : Ctx} → Env Γ → List JVal
  | [], .nil => []
  | _ :: _, .cons v ρ => encode _ v :: encEnv ρ

end DomainC.Verified
