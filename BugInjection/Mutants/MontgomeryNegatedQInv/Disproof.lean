import BugInjection.Mutants.MontgomeryNegatedQInv.NonVacuity

namespace BugInjection.Mutants.MontgomeryNegatedQInv

open LibcruxCodeCert.Spec

/-- Machine-checked `0 sorry` disproof of `S2` (`MontgomeryReduceSound`)
    when `q^{-1} mod 2^16 = 62209` is replaced with `3327`. -/
theorem disproof : ¬ MontgomeryReduceSound montgomeryMutantElement := by
  intro h
  have hnv := nonvacuous
  exact hnv.2.1 (h witnessV hnv.1).2.2

/-- Machine-checked `0 sorry` disproof of `S6` (`NttCoreSound`) for the induced
    mutated forward NTT butterfly on `(a = 0, b = 1, zeta = 1)`. -/
theorem disproof_ntt :
    ¬ NttCoreSound nttButterflyMutant invNttButterfly nttMultiplyBinomials := by
  intro h
  have hf := h.1 0 1 1 3328
    (by simp only [absLe]; omega)
    (by simp only [absLe]; omega)
    (by simp only [fitsI16, I16_MIN, I16_MAX]; omega)
    (by simp only [absLe, HALF_MODULUS]; omega)
  have hmod := hf.2.2.1
  have hneq : (nttButterflyMutant 0 1 1).1 % FIELD_MODULUS ≠
      (0 + 1 * 1 * MONT_R_INV_MOD_Q) % FIELD_MODULUS := by decide
  exact hneq hmod

end BugInjection.Mutants.MontgomeryNegatedQInv
