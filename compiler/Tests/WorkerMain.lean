import Registry
import Tests.Fixtures.SorryOrder
import Tests.Fixtures.OverrideOrder
import Tests.Fixtures.RecursiveOrder
import Tests.Fixtures.WeakClaims
import Tests.Fixtures.Explore
import Tests.Fixtures.Variants
import Tests.Fixtures.Options
import Tests.Fixtures.Reached
import Tests.Fixtures.ListOps
/-! Test-only worker: production entries plus negative fixtures. Never shipped. -/
open DomainC

def testEntries : List Worker.Entry := Registry.entries ++ [
  { name := "Test.SorryOrder", module := `Tests.Fixtures.SorryOrder,
    machine := some ``Test.SorryOrder.spec,
    safety := [``Test.SorryOrder.bogus], fileStem := "sorry_order" },
  { name := "Test.MissingProof", module := `Order,
    machine := some ``Domain.Order.spec,
    safety := [`Domain.Order.no_such_theorem], fileStem := "missing" },
  { name := "Test.OverrideOrder", module := `Tests.Fixtures.OverrideOrder,
    machine := some ``Test.OverrideOrder.spec,
    safety := [], fileStem := "override" },
  { name := "Test.RecursiveOrder", module := `Tests.Fixtures.RecursiveOrder,
    machine := some ``Domain.Order.spec,
    safety := [], fileStem := "recursive",
    irDecls := [``Test.RecursiveOrder.ok, ``Test.RecursiveOrder.countdown] },
  { name := "Test.LowerOk", module := `Tests.Fixtures.RecursiveOrder,
    machine := some ``Domain.Order.spec,
    safety := [], fileStem := "lowerok", irDecls := [``Test.RecursiveOrder.ok] },
  { name := "Test.BrokenProof", module := `Test.BrokenProof, fileStem := "broken",
    safety := [`Test.BrokenProof.withdraw_never_fails, `Test.BrokenProof.fine],
    source := some "../tests/fixtures/verify/BrokenProof.lean" },
  { name := "Test.SorryProof", module := `Test.SorryProof, fileStem := "sorryproof",
    safety := [`Test.SorryProof.claim], source := some "../tests/fixtures/verify/SorryProof.lean" },
  { name := "Test.TypeError", module := `Test.TypeError, fileStem := "typeerror",
    safety := [`Test.TypeError.trivialOk], source := some "../tests/fixtures/verify/TypeError.lean" },
  { name := "Test.AmbiguousRules", module := `Test.AmbiguousRules, fileStem := "ambiguous",
    safety := [`Test.AmbiguousRules.exclusive], source := some "../tests/fixtures/verify/AmbiguousRules.lean" },
  { name := "Test.UnrelatedClaim", module := `Tests.Fixtures.WeakClaims, machine := some ``Domain.Order.spec,
    safety := [``Test.WeakClaims.trueClaim], fileStem := "unrelated" },
  { name := "Test.FieldSorry", module := `Tests.Fixtures.WeakClaims, machine := some ``Test.WeakClaims.badSpec,
    safety := [], fileStem := "fieldsorry" },
  { name := "Test.ExploreBad", module := `Tests.Fixtures.Explore, machine := some ``Domain.Order.spec,
    invariantCheck := some ``Test.Explore.neverShipped, safety := [], fileStem := "explorebad" },
  { name := "Test.ExploreOk", module := `Tests.Fixtures.Explore, machine := some ``Domain.Order.spec,
    invariantCheck := some ``Test.Explore.anything, safety := [], fileStem := "exploreok" },
  { name := "Test.MachineWithLogic", module := `Tests.Fixtures.RecursiveOrder, machine := some ``Domain.Order.spec,
    safety := [], fileStem := "mwl", irDecls := [``Test.RecursiveOrder.ok] },
  -- #82: variants (constructors with data) and pattern matching
  { name := "Test.Variants", module := `Tests.Fixtures.Variants,
    safety := [``VariantFix.apply_cancelled, ``VariantFix.apply_refund_paid],
    irDecls := [``VariantFix.apply, ``VariantFix.emit, ``VariantFix.proRevenue], fileStem := "variants" },
  -- #110: pattern matching on Option
  { name := "Test.Options", module := `Tests.Fixtures.Options, safety := [``OptionFix.qtyOf_none],
    irDecls := [``OptionFix.pick, ``OptionFix.qtyOf, ``OptionFix.largeQty, ``OptionFix.need], fileStem := "options" },
  -- #111: list operations desugared to foldl
  { name := "Test.ListOps", module := `Tests.Fixtures.ListOps, safety := [``ListOpsFix.has_add],
    irDecls := [``ListOpsFix.bump, ``ListOpsFix.drop, ``ListOpsFix.has, ``ListOpsFix.allPositive,
                ``ListOpsFix.lookup, ``ListOpsFix.add, ``ListOpsFix.qtys], fileStem := "listops" },
  -- #117: an abstract state only reachable through commands
  { name := "Test.Reached", module := `Tests.Fixtures.Reached, dataDecider := true,
    safety := [``ReachedFix.clear_empties],
    irDecls := [``ReachedFix.decide, ``ReachedFix.evolve],
    abstraction := some (``ReachedFix.absState, ``ReachedFix.decide, ``ReachedFix.evolve),
    fileStem := "reached" } ]


def main : IO UInt32 := Worker.main testEntries
