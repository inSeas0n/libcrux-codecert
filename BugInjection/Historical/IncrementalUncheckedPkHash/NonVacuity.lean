import BugInjection.Historical.IncrementalUncheckedPkHash.Witness

namespace BugInjection.Historical.IncrementalUncheckedPkHash

open LibcruxCodeCert.Spec

theorem nonvacuous :
    (∀ t ∈ witnessKp.pk2Triples, t.1 < 256 ∧ t.2.1 < 256 ∧ t.2.2 < 256) ∧
    (∀ x ∈ witnessKp.skCoeffs, fitsI16 x) ∧
    (∀ x ∈ witnessKp.matrixCoeffs, fitsI16 x) ∧
    mutantValidateKp witnessKp = true ∧
    validateIncrementalKeyPair witnessKp = false ∧
    witnessKp.computedPkHash ≠ witnessKp.storedPkHash := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro t ht; simp only [witnessKp, List.mem_singleton] at ht; subst ht; decide
  · intro x hx; simp only [witnessKp, List.mem_singleton] at hx; subst hx
    simp only [fitsI16, I16_MIN, I16_MAX]; omega
  · intro x hx; simp only [witnessKp, List.mem_singleton] at hx; subst hx
    simp only [fitsI16, I16_MIN, I16_MAX]; omega

end BugInjection.Historical.IncrementalUncheckedPkHash
