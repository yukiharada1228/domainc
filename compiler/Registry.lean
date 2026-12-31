import DomainC.Worker
import Order
import Account
import Expense
import Ledger
import Bank
import Subscription
import Inventory
import Fulfillment
import Checkout
/-!
# Production entry-point registry (P1)

Only entries listed here are processed; arbitrary Lean declarations are never
translated. Test fixtures live in `Tests/WorkerMain.lean`, not here.
-/
namespace DomainC.Registry

def entries : List DomainC.Worker.Entry := [
  { name := "Domain.Order", module := `Order, machine := some ``Domain.Order.spec,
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
    fileStem := "account", source := some "../examples/account/Account.lean" },
  { name := "Domain.Expense", module := `Expense, machine := some ``Domain.Expense.spec,
    safety := [``Domain.Expense.rules_exclusive, ``Domain.Expense.step_iff_rules,
               ``Domain.Expense.only_finance_pays, ``Domain.Expense.finance_pays,
               ``Domain.Expense.two_approvals_needed, ``Domain.Expense.paid_is_terminal,
               ``Domain.Expense.send_back_then_resubmit, ``Domain.Expense.table_size,
               ``Domain.Expense.decide_iff_rules, ``Domain.Expense.machine_step_eq],
    fileStem := "expense", source := some "../examples/expense/Expense.lean" },
  { name := "Domain.OrderES", module := `Order, machine := some ``Domain.Order.esSpec,
    decider := some ``Domain.Order.decider,
    safety := [``Domain.Order.decider_exclusive, ``Domain.Order.decider_step_eq,
               ``Domain.Order.step_is_fold, ``Domain.Order.esMachine_step_eq,
               ``Domain.Order.decider_shipped_cannot_cancel, ``Domain.Order.decider_cancelled_terminal,
               ``Domain.Order.replay_example],
    fileStem := "order_es", source := some "../examples/order/Order.lean" },
  { name := "Domain.Ledger", module := `Ledger,
    safety := [``Domain.Ledger.total_append, ``Domain.Ledger.count_spec,
               ``Domain.Ledger.applyAll_le, ``Domain.Ledger.net_spec],
    irDecls := [``Domain.Ledger.total, ``Domain.Ledger.count, ``Domain.Ledger.net, ``Domain.Ledger.applyAll],
    fileStem := "ledger", source := some "../examples/ledger/Ledger.lean" },
  { name := "Domain.Bank", module := `Bank, dataDecider := true,
    safety := [``Domain.Bank.step_preserves, ``Domain.Bank.replay_nonneg, ``Domain.Bank.frozen_rejects,
               ``Domain.Bank.replay_append, ``Domain.Bank.totalDeposited_append, ``Domain.Bank.upcast_compatible,
               ``Domain.Bank.replay_eq, ``Domain.Bank.totalDeposited_eq, ``Domain.Bank.replay_isValid],
    irDecls := [``Domain.Bank.decide, ``Domain.Bank.evolve, ``Domain.Bank.replay, ``Domain.Bank.totalDeposited,
                ``Domain.Bank.upcast, ``Domain.Bank.replayV2],
    abstraction := some (``Domain.Bank.absState, ``Domain.Bank.decide, ``Domain.Bank.evolve),
    abstractDomain := some ``Domain.Bank.isValid,
    eventSchemas := [``Domain.Bank.Event, ``Domain.Bank.EventV2],
    upcasts := [``Domain.Bank.upcast_compatible],
    upcastValidity := [``Domain.Bank.upcast_valid],
    fileStem := "bank", source := some "../examples/bank/Bank.lean" },
  { name := "Domain.Subscription", module := `Subscription, dataDecider := true,
    safety := [``Domain.Subscription.step_preserves, ``Domain.Subscription.replay_safe,
               ``Domain.Subscription.refunded_le_charged, ``Domain.Subscription.trial_uncharged,
               ``Domain.Subscription.prorate_le, ``Domain.Subscription.cancelled_rejects,
               ``Domain.Subscription.replay_append, ``Domain.Subscription.replay_eq,
               ``Domain.Subscription.netRevenue_eq, ``Domain.Subscription.replay_isValid,
               ``Domain.Subscription.billing_matches_state, ``Domain.Subscription.billing_refunded_le_charged,
               ``Domain.Subscription.runtime_money_safe, ``Domain.Subscription.runtime_billing_refunded_le_charged,
               ``Domain.Subscription.runtime_billing_recovers,
               ``Domain.Subscription.runtime_money_safe_despite_read_model_damage],
    irDecls := [``Domain.Subscription.initial, ``Domain.Subscription.decide, ``Domain.Subscription.evolve,
                ``Domain.Subscription.replay, ``Domain.Subscription.netRevenue, ``Domain.Subscription.prorate,
                ``Domain.Subscription.billingInitial, ``Domain.Subscription.billingStep,
                ``Domain.Subscription.billingNet, ``Domain.Subscription.billingCovers],
    projections := [("billing", ``Domain.Subscription.billingInitial, ``Domain.Subscription.billingStep)],
    queries := [("billing", ``Domain.Subscription.billingNet), ("billing", ``Domain.Subscription.billingCovers)],
    abstraction := some (``Domain.Subscription.absState, ``Domain.Subscription.decide, ``Domain.Subscription.evolve),
    abstractDomain := some ``Domain.Subscription.isValid,
    eventSchemas := [``Domain.Subscription.Event],
    fileStem := "subscription", source := some "../examples/subscription/Subscription.lean" },
  { name := "Domain.Inventory", module := `Inventory, dataDecider := true,
    safety := [``Domain.Inventory.step_preserves, ``Domain.Inventory.replay_safe,
               ``Domain.Inventory.reserved_le_onHand, ``Domain.Inventory.orders_unique,
               ``Domain.Inventory.ship_only_reserved, ``Domain.Inventory.adjust_records_reason,
               ``Domain.Inventory.replay_eq, ``Domain.Inventory.replay_isValid],
    irDecls := [``Domain.Inventory.initial, ``Domain.Inventory.decide, ``Domain.Inventory.evolve,
                ``Domain.Inventory.replay],
    abstraction := some (``Domain.Inventory.absState, ``Domain.Inventory.decide, ``Domain.Inventory.evolve),
    abstractDomain := some ``Domain.Inventory.isValid,
    eventSchemas := [``Domain.Inventory.Event],
    fileStem := "inventory", source := some "../examples/inventory/Inventory.lean" },
  -- ADR-0067: a saga. Its obligations (stage 1) under `saga.*`, the model of
  -- driving it (stage 2, `saga := true`: `runtime.saga.*`), and the layers that
  -- drive it from its pure functions (stage 3b, `generate --arch clean`).
  { name := "Domain.Fulfillment", module := `Fulfillment, saga := true,
    sagaObligations := [("saga.terminates", ``Domain.Fulfillment.terminates),
                        ("saga.compensates", ``Domain.Fulfillment.compensates),
                        ("saga.compensation_accepted.release", ``Domain.Fulfillment.release_accepted)],
    safety := [``Domain.Fulfillment.compensation_reserve, ``Domain.Fulfillment.replyTo_reply,
               ``Domain.Fulfillment.naive_misses_late_reservation, ``Domain.Fulfillment.runtime_compensates],
    irDecls := [``Domain.Fulfillment.initial, ``Domain.Fulfillment.react, ``Domain.Fulfillment.terminal,
                ``Domain.Fulfillment.completed, ``Domain.Fulfillment.replyTo, ``Domain.Fulfillment.reply,
                ``Domain.Fulfillment.compensation],
    fileStem := "fulfillment", source := some "../examples/fulfillment/Fulfillment.lean" },
  -- ADR-0067 stage 4: two commands in flight at once
  { name := "Domain.Checkout", module := `Checkout, saga := true,
    sagaObligations := [("saga.terminates", ``Domain.Checkout.terminates),
                        ("saga.compensates", ``Domain.Checkout.compensates),
                        ("saga.compensation_accepted.release", ``Domain.Checkout.release_accepted),
                        ("saga.compensation_accepted.cancel_hold", ``Domain.Checkout.cancelHold_accepted)],
    safety := [``Domain.Checkout.compensation_reserve, ``Domain.Checkout.compensation_hold,
               ``Domain.Checkout.replyTo_reply, ``Domain.Checkout.runtime_compensates,
               ``Domain.Checkout.timedOut_after_completed, ``Domain.Checkout.timedOut_gives_up_only_unsettled,
               ``Domain.Checkout.timer_cancelled, ``Domain.Checkout.compensation_timer,
               ``Domain.Checkout.deadline_fires_once, ``Domain.Checkout.deadline_cancelled_no_fire,
               ``Domain.Checkout.deadline_not_early],
    irDecls := [``Domain.Checkout.initial, ``Domain.Checkout.react, ``Domain.Checkout.terminal,
                ``Domain.Checkout.completed, ``Domain.Checkout.replyTo, ``Domain.Checkout.reply,
                ``Domain.Checkout.compensation],
    fileStem := "checkout", source := some "../examples/checkout/Checkout.lean" } ]

end DomainC.Registry
