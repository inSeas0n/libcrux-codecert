import BugInjection.Mutants.CompressRoundingOffByOne.NonVacuity

namespace BugInjection.Mutants.CompressRoundingOffByOne

open LibcruxCodeCert.Spec

/-- Machine-checked `0 sorry` disproof of `S4` (`CompressSound`) on the unique
    1-in-3329 rounding boundary witness `(d = 4, fe = 104)`. -/
theorem disproof :
    ¬ CompressSound compressMessageCoefficient compressCtMutant := by
  intro h
  have hnv := nonvacuous
  have heq := h.2 witnessD witnessFe hnv.1 hnv.2.1
  rw [hnv.2.2.1, hnv.2.2.2.1] at heq
  exact Nat.noConfusion heq

end BugInjection.Mutants.CompressRoundingOffByOne
