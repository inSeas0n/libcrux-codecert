import BugInjection.Historical.IncrementalStateOutOfRange.Witness

namespace BugInjection.Historical.IncrementalStateOutOfRange

open LibcruxCodeCert.Spec

theorem nonvacuous :
    (∀ x ∈ witnessR, fitsI16 x) ∧
    (∀ x ∈ witnessE2, fitsI16 x) ∧
    mutantValidateState witnessR witnessE2 = true ∧
    validateEncapsState witnessR witnessE2 = false := by
  refine ⟨?_, ?_, rfl, by decide⟩
  · intro x hx; simp only [witnessR, List.mem_singleton] at hx; subst hx
    simp only [fitsI16, I16_MIN, I16_MAX]; omega
  · intro x hx; simp only [witnessE2, List.mem_singleton] at hx; subst hx
    simp only [fitsI16, I16_MIN, I16_MAX]; omega

end BugInjection.Historical.IncrementalStateOutOfRange
