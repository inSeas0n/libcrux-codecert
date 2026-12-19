import BugInjection.Mutants.BarrettRoundingBiasDrop.NonVacuity

namespace BugInjection.Mutants.BarrettRoundingBiasDrop

open LibcruxCodeCert.Spec

/-- Machine-checked `0 sorry` disproof of `S1` (`BarrettReduceSound`)
    when `+(BARRETT_R >> 1)` is dropped in `barrett_reduce_element`. -/
theorem disproof : ¬ BarrettReduceSound barrettMutantTrace := by
  intro h
  have hnv := nonvacuous
  have hb := (h witnessV hnv.1).2.1
  rw [hnv.2.1] at hb
  simp only [absLe, FIELD_MAX] at hb
  omega

end BugInjection.Mutants.BarrettRoundingBiasDrop
