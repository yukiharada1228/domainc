/-! Negative fixture: `native_decide` adds `Lean.ofReduceBool`, rejected in strict mode. -/
namespace Test.NativeDecide
theorem viaNative : 2 + 2 = 4 := by native_decide
theorem viaDecide : 2 + 2 = 4 := by decide
axiom customAxiom : 1 = 2
theorem viaAxiom : 1 = 2 := customAxiom
end Test.NativeDecide
