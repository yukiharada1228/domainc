import DomainC.Worker
import Order
/-!
# Production entry-point registry (P1)

Only entries listed here are processed; arbitrary Lean declarations are never
translated. Test fixtures live in `Tests/WorkerMain.lean`, not here.
-/
namespace DomainC.Registry

def entries : List DomainC.Worker.Entry := [
  { name := "Domain.Order", module := `Order, specConst := ``Domain.Order.spec,
    spec := Domain.Order.spec,
    safety := [``Domain.Order.shipped_cannot_cancel, ``Domain.Order.cancelled_is_terminal,
               ``Domain.Order.approved_can_cancel, ``Domain.Order.success_count,
               ``Domain.Order.table_size],
    fileStem := "order" } ]

end DomainC.Registry
