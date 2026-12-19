import BugInjection.Mutants.ValidatePkSkipCondSub.Witness

namespace BugInjection.Mutants.ValidatePkSkipCondSub

open LibcruxCodeCert.Spec

theorem nonvacuous :
    validatePkMutant 1 13 0 = true ∧
    validatePkTriple 1 13 0 = false ∧
    (deserialize12Pair 1 13 0).1 = 3329 := by
  exact ⟨by decide, by decide, by decide⟩

end BugInjection.Mutants.ValidatePkSkipCondSub
