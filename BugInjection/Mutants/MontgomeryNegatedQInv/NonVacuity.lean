import BugInjection.Mutants.MontgomeryNegatedQInv.Witness

namespace BugInjection.Mutants.MontgomeryNegatedQInv

open LibcruxCodeCert.Spec

theorem nonvacuous :
    absLe witnessV (FIELD_MAX * MONTGOMERY_R) ∧
    montgomeryMutantElement witnessV % FIELD_MODULUS ≠
      (witnessV * MONT_R_INV_MOD_Q) % FIELD_MODULUS ∧
    montgomeryReduceElement witnessV % FIELD_MODULUS =
      (witnessV * MONT_R_INV_MOD_Q) % FIELD_MODULUS := by
  refine ⟨by simp only [absLe, witnessV, FIELD_MAX, MONTGOMERY_R]; omega, by decide, by decide⟩

end BugInjection.Mutants.MontgomeryNegatedQInv
