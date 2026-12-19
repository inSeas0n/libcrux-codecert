import BugInjection.Mutants.BarrettRoundingBiasDrop.Witness

namespace BugInjection.Mutants.BarrettRoundingBiasDrop

open LibcruxCodeCert.Spec

theorem nonvacuous :
    absLe witnessV BARRETT_INPUT_BOUND ∧
    (barrettMutantTrace witnessV).result = 3329 ∧
    (barrettReduceTrace witnessV).result = 0 := by
  refine ⟨by simp only [absLe, witnessV, BARRETT_INPUT_BOUND]; omega, by decide, by decide⟩

end BugInjection.Mutants.BarrettRoundingBiasDrop
