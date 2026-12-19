import BugInjection.Mutants.CtSelectInvertedMask.NonVacuity

namespace BugInjection.Mutants.CtSelectInvertedMask

open LibcruxCodeCert.Spec

/-- Machine-checked `0 sorry` disproof of `S8` (`CtFoSelectSound`) when
    `select_ct` swaps `mask` and `!mask`. -/
theorem disproof : ¬ CtFoSelectSound ctCompareSelectMutant := by
  intro h
  have hnv := nonvacuous
  have heq := h witnessC witnessC witnessLhsS witnessRhsS rfl rfl
  simp only [↓reduceIte] at heq
  rw [hnv.1] at heq
  exact hnv.2.2 heq.symm

end BugInjection.Mutants.CtSelectInvertedMask
