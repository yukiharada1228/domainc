import DomainC.Worker
import Order
import Account
/-!
# Production entry-point registry (P1)

Only entries listed here are processed; arbitrary Lean declarations are never
translated. Test fixtures live in `Tests/WorkerMain.lean`, not here.
-/
namespace DomainC.Registry

def entries : List DomainC.Worker.Entry := [
  { name := "Domain.Order", module := `Order, machine := some (``Domain.Order.spec, Domain.Order.spec),
    safety := [``Domain.Order.shipped_cannot_cancel, ``Domain.Order.cancelled_is_terminal,
               ``Domain.Order.approved_can_cancel, ``Domain.Order.success_count,
               ``Domain.Order.table_size],
    fileStem := "order", source := some "../examples/order/Order.lean" },
  { name := "Domain.Account", module := `Account,
    safety := [``Domain.Account.withdraw_conserves, ``Domain.Account.withdraw_insufficient,
               ``Domain.Account.withdraw_exact, ``Domain.Account.frozen_blocks_withdraw,
               ``Domain.Account.frozen_blocks_deposit, ``Domain.Account.deposit_then_withdraw,
               ``Domain.Account.netChange_spec],
    irDecls := [``Domain.Account.deposit, ``Domain.Account.withdraw, ``Domain.Account.netChange],
    fileStem := "account", source := some "../examples/account/Account.lean" } ]

end DomainC.Registry
