import BugInjection.Historical.IncrementalStateOutOfRange.NonVacuity

namespace BugInjection.Historical.IncrementalStateOutOfRange

open LibcruxCodeCert.Spec

/-- Machine-checked `0 sorry` disproof of `S9` (`IncrementalGuardSound`)
    when `EncapsState::try_from_bytes` omits `i16s_in_range` (reverting `ed223354be`). -/
theorem disproof :
    ¬ IncrementalGuardSound validateIncrementalKeyPair mutantValidateState := by
  intro h
  have hnv := nonvacuous
  have hres := h.2 witnessR witnessE2 hnv.1 hnv.2.1 hnv.2.2.1
  have hmem : (32767 : Int) ∈ witnessR := by simp [witnessR]
  have hb := hres.1 32767 hmem
  simp only [absLe, FIELD_MAX] at hb
  omega

end BugInjection.Historical.IncrementalStateOutOfRange
