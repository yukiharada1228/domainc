import Registry
import Tests.Fixtures.SorryOrder
import Tests.Fixtures.OverrideOrder
import Tests.Fixtures.RecursiveOrder
/-! Test-only worker: production entries plus negative fixtures. Never shipped. -/
open DomainC

def testEntries : List Worker.Entry := Registry.entries ++ [
  { name := "Test.SorryOrder", module := `Tests.Fixtures.SorryOrder,
    machine := some (``Test.SorryOrder.spec, Test.SorryOrder.spec),
    safety := [``Test.SorryOrder.bogus], fileStem := "sorry_order" },
  { name := "Test.MissingProof", module := `Order,
    machine := some (``Domain.Order.spec, Domain.Order.spec),
    safety := [`Domain.Order.no_such_theorem], fileStem := "missing" },
  { name := "Test.OverrideOrder", module := `Tests.Fixtures.OverrideOrder,
    machine := some (``Test.OverrideOrder.spec, Test.OverrideOrder.spec),
    safety := [], fileStem := "override" },
  { name := "Test.RecursiveOrder", module := `Tests.Fixtures.RecursiveOrder,
    machine := some (``Domain.Order.spec, Domain.Order.spec),
    safety := [], fileStem := "recursive",
    irDecls := [``Test.RecursiveOrder.ok, ``Test.RecursiveOrder.countdown] },
  { name := "Test.LowerOk", module := `Tests.Fixtures.RecursiveOrder,
    machine := some (``Domain.Order.spec, Domain.Order.spec),
    safety := [], fileStem := "lowerok", irDecls := [``Test.RecursiveOrder.ok] } ]

def main : IO UInt32 := Worker.main testEntries
