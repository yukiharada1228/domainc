import Registry
import Tests.Fixtures.SorryOrder
import Tests.Fixtures.OverrideOrder
/-! Test-only worker: production entries plus negative fixtures. Never shipped. -/
open DomainC

def testEntries : List Worker.Entry := Registry.entries ++ [
  { name := "Test.SorryOrder", module := `Tests.Fixtures.SorryOrder,
    specConst := ``Test.SorryOrder.spec, spec := Test.SorryOrder.spec,
    safety := [``Test.SorryOrder.bogus], fileStem := "sorry_order" },
  { name := "Test.MissingProof", module := `Order,
    specConst := ``Domain.Order.spec, spec := Domain.Order.spec,
    safety := [`Domain.Order.no_such_theorem], fileStem := "missing" },
  { name := "Test.OverrideOrder", module := `Tests.Fixtures.OverrideOrder,
    specConst := ``Test.OverrideOrder.spec, spec := Test.OverrideOrder.spec,
    safety := [], fileStem := "override" } ]

def main : IO UInt32 := Worker.main testEntries
