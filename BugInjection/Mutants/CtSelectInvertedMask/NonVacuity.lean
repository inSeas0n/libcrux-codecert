import BugInjection.Mutants.CtSelectInvertedMask.Witness

namespace BugInjection.Mutants.CtSelectInvertedMask

open LibcruxCodeCert.Spec

theorem nonvacuous :
    ctCompareSelectMutant witnessC witnessC witnessLhsS witnessRhsS = witnessRhsS ∧
    ctCompareSelect witnessC witnessC witnessLhsS witnessRhsS = witnessLhsS ∧
    witnessLhsS ≠ witnessRhsS := by
  exact ⟨by decide, by decide, by decide⟩

end BugInjection.Mutants.CtSelectInvertedMask
