import DomainC.IR.Value
import DomainC.Backend.IRTypeScript
import DomainC.Verification.Gate
import DomainC.Verified.Print
import DomainC.Backend.GoIR
import DomainC.Backend.RustIR
import DomainC.Backend.PythonIR
/-! Coverage self-test for the IR → TypeScript backend (all IR constructs).
Usage: irts-selftest <outDir>
Writes `cover.ts` and `cases.json` (fn, arg, expected result from the Lean IR
evaluator). The e2e test compiles the TS, runs it under node and compares.
Also checks that colliding names are rejected; exit 1 on any failure. -/
open Lean DomainC.IR DomainC.Backend DomainC.Verification

/-- Test-only certification with a fabricated proved obligation. -/
def certT (entry : String) (ds : List Def) : Except String VerifiedIR :=
  certifyIR entry ds #[{ id := "t", status := "proved", decl := "t" }] #[]

def emitT (entry : String) (ds : List Def) : Except String String := do
  IRTS.emitModule (← certT entry ds)

def E : Ty := .enum "E" ["a", "b", "c"]
def n (k : Nat) : UExpr := .litNat k

def Inner : Ty := .named "Inner" ["only"] .int
def Rec3 : Ty := .named "Rec3" ["a", "b", "c"] (.prod .nat (.prod .bool Inner))

def defs : List UDef := [
  { id := "cover.rec", param := Rec3, result := Rec3,
    -- swap-ish update: a := a + 1, b := !b, c := { only := -only }
    body := .wrap Rec3 (.pair (.bin "nat.add" (.fst (.unwrap (.var 0))) (n 1))
      (.pair (.un "bool.not" (.fst (.snd (.unwrap (.var 0)))))
        (.wrap Inner (.un "int.neg" (.unwrap (.snd (.snd (.unwrap (.var 0))))))))) },
  { id := "cover.optCase", param := .option .nat, result := .nat,
    body := .caseOption (.var 0) (n 0) (.bin "nat.add" (.var 0) (n 1)) },
  { id := "cover.sumCase", param := .sum .nat .int, result := .int,
    body := .caseSum (.var 0) (.un "nat.toInt" (.var 0)) (.un "int.neg" (.var 0)) },
  { id := "cover.resCase", param := .result .bool .nat, result := .nat,
    body := .caseResult (.var 0) (.ite (.var 0) (n 1) (n 2)) (.bin "nat.mul" (.var 0) (.var 0)) },
  { id := "cover.build", param := .nat, result := .prod (.option .nat) (.prod (.sum .nat .int) (.result .unit .bool)),
    body := .pair (.ite (.bin "nat.lt" (.var 0) (n 3)) (.none .nat) (.some (.bin "nat.sub" (.var 0) (n 3))))
      (.pair (.ite (.bin "nat.eq" (.var 0) (n 0)) (.inr .nat (.litInt (-1))) (.inl .int (.var 0)))
        (.ite (.bin "nat.le" (.var 0) (n 5)) (.ok .unit (.litBool true)) (.err .bool .unit))) },
  { id := "cover.enumOps", param := .prod E .bool, result := .prod .bool .bool,
    body := .pair (.enumEq (.fst (.var 0)) (.enumLit E 1))
      (.bin "bool.eq" (.snd (.var 0)) (.un "bool.not" (.bin "bool.or" (.litBool false) (.bin "bool.and" (.snd (.var 0)) (.litBool true))))) },
  { id := "cover.intOps", param := .prod .int .int, result := .prod .int (.prod .bool .bool),
    body := .let_ (.bin "int.mul" (.fst (.var 0)) (.snd (.var 0)))
      (.pair (.bin "int.sub" (.bin "int.add" (.var 0) (.litInt 7)) (.fst (.var 1)))
        (.pair (.bin "int.lt" (.var 0) (.litInt 0)) (.bin "int.le" (.snd (.var 1)) (.var 0)))) },
  { id := "cover.helper", param := .nat, result := .nat, body := .bin "nat.mul" (.var 0) (n 2), export_ := false },
  { id := "cover.calls", param := .nat, result := .nat,
    body := .callRef "cover.helper" (.callRef "cover.helper" (.var 0)) },
  { id := "cover.unitId", param := .unit, result := .unit, body := .var 0 },
  -- D20 lists: sum with foldl, prepend, length (element unused), nested let/case
  { id := "cover.sum", param := .list .nat, result := .nat,
    body := .foldl (.bin "nat.add" (.var 1) (.var 0)) (n 0) (.var 0) },
  { id := "cover.prepend", param := .prod .int (.list .int), result := .list .int,
    body := .cons (.fst (.var 0)) (.cons (.un "int.neg" (.fst (.var 0))) (.snd (.var 0))) },
  { id := "cover.len", param := .list (.option .bool), result := .nat,
    body := .foldl (.bin "nat.add" (.var 1) (n 1)) (n 0) (.var 0) },
  { id := "cover.someCount", param := .list (.option .bool), result := .nat,
    body := .foldl (.caseOption (.var 0) (.var 1) (.ite (.var 0) (.bin "nat.add" (.var 2) (n 1)) (.var 2))) (n 0) (.var 0) },
  { id := "cover.unusedLet", param := .nat, result := .nat, body := .let_ (.bin "nat.mul" (.var 0) (n 2)) (.var 1) },
  -- review A2: arrow bodies that are object literals (let / case binders / fold steps)
  { id := "cover.letSome", param := .nat, result := .option .nat,
    body := .let_ (.bin "nat.add" (.var 0) (n 1)) (.some (.var 0)) },
  { id := "cover.mapOpt", param := .option .nat, result := .option .nat,
    body := .caseOption (.var 0) (.none .nat) (.some (.bin "nat.add" (.var 0) (n 1))) },
  { id := "cover.letNone", param := .nat, result := .option .nat, body := .let_ (.var 0) (.none .nat) },
  { id := "cover.foldOpt", param := .list .nat, result := .option .nat,
    body := .foldl (.some (.var 0)) (.none .nat) (.var 0) },
  -- #81: Nat division and remainder (total: x / 0 = 0, x % 0 = x)
  { id := "cover.divMod", param := .prod .nat .nat, result := .prod .nat .nat,
    body := .pair (.bin "nat.div" (.fst (.var 0)) (.snd (.var 0))) (.bin "nat.mod" (.fst (.var 0)) (.snd (.var 0))) },
  -- #97: list literals of tuples with two or more elements, and a spread tail
  { id := "cover.pairList", param := .nat, result := .list (.prod E .nat),
    body := .cons (.pair (.enumLit E 0) (n 0)) (.cons (.pair (.enumLit E 1) (.var 0)) (.cons (.pair (.enumLit E 2) (n 7)) (.nil (.prod E .nat)))) },
  -- #100: a function taking an enum directly (Rust: no clone on &'static str)
  { id := "cover.enumArg", param := E, result := .prod .nat .bool,
    body := .pair (.ite (.enumEq (.var 0) (.enumLit E 2)) (n 3000) (n 1000)) (.enumEq (.var 0) (.var 0)) },
  -- #82: a record without fields (constructor without data)
  { id := "cover.emptyRec", param := .bool, result := .sum (.named "Empty" [] .unit) .nat,
    body := .ite (.var 0) (.inl .nat (.wrap (.named "Empty" [] .unit) .unit)) (.inr (.named "Empty" [] .unit) (n 3)) },
  -- #106: a one-field record around an enum is Copy in Rust (no clone)
  { id := "cover.namedEnum", param := .named "Wrap" ["e"] E, result := .bool,
    body := .let_ (.var 0) (.enumEq (.unwrap (.var 0)) (.enumLit E 1)) },
  { id := "cover.prependTwo", param := .list (.prod E .nat), result := .list (.prod E .nat),
    body := .cons (.pair (.enumLit E 0) (n 1)) (.cons (.pair (.enumLit E 1) (n 2)) (.var 0)) } ]

def args : List (String × Json) :=
  let nat (k : Nat) := Json.mkObj [("$nat", toString k)]
  let int (k : Int) := Json.mkObj [("$int", toString k)]
  let tag (t : String) (v : Option (String × Json)) := Json.mkObj ([("_tag", Json.str t)] ++ v.toList)
  let rec3 (a : Nat) (b : Bool) (c : Int) := Json.mkObj [("a", nat a), ("b", b), ("c", Json.mkObj [("only", int c)])]
  let pr (a b : Nat) := Json.arr #[nat a, nat b]
  let ent (c : String) (k : Nat) := Json.arr #[Json.str c, nat k]
  [ ("cover.namedEnum", Json.mkObj [("e", Json.str "b")]), ("cover.namedEnum", Json.mkObj [("e", Json.str "a")]),
    ("cover.emptyRec", Json.bool true), ("cover.emptyRec", Json.bool false),
    ("cover.enumArg", Json.str "a"), ("cover.enumArg", Json.str "c"),
    ("cover.pairList", nat 5), ("cover.prependTwo", Json.arr #[]), ("cover.prependTwo", Json.arr #[ent "c" 9]),
    ("cover.divMod", pr 7 2), ("cover.divMod", pr 7 0), ("cover.divMod", pr 0 0), ("cover.divMod", pr 0 5),
    ("cover.divMod", pr 6 3), ("cover.divMod", pr 9007199254740993 3),
    ("cover.divMod", pr 340282366920938463463374607431768211457 18446744073709551617),
    ("cover.divMod", pr 18446744073709551616 4294967296),
    ("cover.rec", rec3 1 true 5), ("cover.rec", rec3 9007199254740993 false (-9007199254740993)),
    ("cover.rec", Json.mkObj [("a", nat 1), ("b", true)]),
    ("cover.optCase", tag "None" none), ("cover.optCase", tag "Some" (some ("value", nat 41))),
    ("cover.sumCase", tag "Inl" (some ("value", nat 5))), ("cover.sumCase", tag "Inr" (some ("value", int (-9)))),
    ("cover.resCase", tag "Ok" (some ("value", nat 12))), ("cover.resCase", tag "Error" (some ("error", true))),
    ("cover.resCase", tag "Error" (some ("error", false))),
    ("cover.build", nat 0), ("cover.build", nat 4), ("cover.build", nat 9),
    ("cover.enumOps", Json.arr #["b", true]), ("cover.enumOps", Json.arr #["c", false]),
    ("cover.intOps", Json.arr #[int (-3), int 4]), ("cover.intOps", Json.arr #[int 9007199254740993, int (-2)]),
    ("cover.calls", nat 3), ("cover.unitId", Json.null),
    ("cover.sum", Json.arr #[]), ("cover.sum", Json.arr #[nat 1, nat 2, nat 9007199254740993]),
    ("cover.prepend", Json.arr #[int 5, Json.arr #[int 1]]),
    ("cover.len", Json.arr #[tag "None" none, tag "Some" (some ("value", true))]),
    ("cover.someCount", Json.arr #[tag "None" none, tag "Some" (some ("value", true)), tag "Some" (some ("value", false)), tag "Some" (some ("value", true))]),
    ("cover.unusedLet", nat 21),
    ("cover.letSome", nat 4), ("cover.mapOpt", tag "Some" (some ("value", nat 1))), ("cover.mapOpt", tag "None" none),
    ("cover.letNone", nat 4), ("cover.foldOpt", Json.arr #[nat 1, nat 2]), ("cover.foldOpt", Json.arr #[]),
    ("cover.sum", Json.arr #[nat 1, int 2]),
    -- malformed: must be rejected identically on both sides
    ("cover.optCase", Json.mkObj [("_tag", "None"), ("value", nat 1)]),
    ("cover.sumCase", tag "Inl" (some ("value", int 5))),
    ("cover.enumOps", Json.arr #["d", true]),
    ("cover.build", Json.mkObj [("$nat", "7"), ("extra", 1)]) ]

def main (argv : List String) : IO UInt32 := do
  let some out := argv.head? | IO.eprintln "usage: irts-selftest <outDir>"; return 2
  let mut ok := true
  let checked ← match checkModule defs with
    | .ok c => pure c
    | .error e => IO.eprintln s!"FAIL check: {e}"; return 1
  let ts ← match emitT "cover" checked with
    | .ok t => pure t
    | .error e => IO.eprintln s!"FAIL emit: {e}"; return 1
  IO.FS.createDirAll out
  IO.FS.writeFile (System.FilePath.mk out / "cover.ts") ts
  -- the verified backend (D16) on the same definitions
  let vts ← match certT "cover" checked >>= DomainC.Verified.emitModule with
    | .ok t => pure t
    | .error e => IO.eprintln s!"FAIL verified emit: {e}"; return 1
  IO.FS.writeFile (System.FilePath.mk out / "cover_verified.ts") vts
  -- Go backend (#67) on the same definitions
  let gsrc ← match certT "cover" checked >>= (DomainC.Backend.GoIR.emitModule · "cover") with
    | .ok t => pure t
    | .error e => IO.eprintln s!"FAIL go emit: {e}"; return 1
  IO.FS.createDirAll (System.FilePath.mk out / "gocover")
  IO.FS.writeFile (System.FilePath.mk out / "gocover" / "cover.go") gsrc
  -- Rust backend (#67)
  let rsrc ← match certT "cover" checked >>= DomainC.Backend.RustIR.emitModule with
    | .ok t => pure t
    | .error e => IO.eprintln s!"FAIL rust emit: {e}"; return 1
  IO.FS.writeFile (System.FilePath.mk out / "cover.rs") rsrc
  -- Python backend (ADR-0045)
  let psrc ← match certT "cover" checked >>= DomainC.Backend.PythonIR.emitModule with
    | .ok t => pure t
    | .error e => IO.eprintln s!"FAIL python emit: {e}"; return 1
  IO.FS.createDirAll (System.FilePath.mk out / "pycover")
  IO.FS.writeFile (System.FilePath.mk out / "pycover" / "cover.py") psrc
  let mut cases := #[]
  for (fn, a) in args do
    let some d := checked.find? (·.id == fn) | IO.eprintln s!"FAIL no def {fn}"; return 1
    unless d.export_ do IO.eprintln s!"FAIL {fn} is not exported"; return 1
    let expected : Json := match d.evalJson a with
      | .ok v => Json.mkObj [("result", v)]
      | .error _ => Json.mkObj [("rejected", true)]
    cases := cases.push (Json.mkObj [("fn", fn.map fun c => if c == '.' then '_' else c), ("arg", a), ("expected", expected)])
  IO.FS.writeFile (System.FilePath.mk out / "cases.json") (Json.arr cases).compress
  -- Negative: colliding / reserved names are rejected by the backend.
  let mk (id : String) (b : UExpr) : Def := match checkDef { id, param := .nat, result := .nat, body := b } with
    | .ok d => d | .error _ => { id, param := .nat, result := .nat, body := .var .here }
  let collide := [mk "X.f_g" (.var 0), mk "X_f.g" (.bin "nat.add" (.var 0) (n 1))]
  -- Two typed calls named "f" with different bodies (cannot come from a
  -- checked module, but the backend must still refuse to merge them).
  let fA : Expr [.nat] .nat := .var .here
  let fB : Expr [.nat] .nat := .bin .natAdd (.var .here) (.litNat 1)
  let collideBody : Expr [.nat] .nat := .bin .natAdd (.call "f" fA (.var .here)) (.call "f" fB (.var .here))
  let callCollide : List Def := [⟨"Y.main", .nat, .nat, collideBody, true, none⟩]
  for (label, ds) in [("entry collision", collide), ("call collision", callCollide),
                      ("prelude name", [mk "natSub" (.var 0)]), ("generated name", [mk "v0" (.var 0)]),
                      ("generated codec", [mk "dec3" (.var 0)]), ("param name", [mk "arg" (.var 0)])] do
    match emitT "neg" ds with
    | .ok _ => IO.eprintln s!"FAIL {label}: accepted"; ok := false
    | .error e => IO.println s!"PASS {label}: {e}"
  -- Malformed IR is rejected by the checker.
  for (label, d) in [("duplicate ctors", ({ id := "z.dup", param := .enum "D" ["a", "a"], result := .unit, body := .unit } : UDef)),
                     ("empty id segment", { id := "A..b", param := .unit, result := .unit, body := .unit }),
                     ("trailing dot", { id := "A.", param := .unit, result := .unit, body := .unit })] do
    match checkDef d with
    | .ok _ => IO.eprintln s!"FAIL {label}: accepted"; ok := false
    | .error e => IO.println s!"PASS {label}: {e}"
  return if ok then 0 else 1
