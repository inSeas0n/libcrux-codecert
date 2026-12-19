import BugInjection.Mutants.ValidatePkSkipCondSub.NonVacuity

namespace BugInjection.Mutants.ValidatePkSkipCondSub

open LibcruxCodeCert.Spec

/-- Machine-checked `0 sorry` disproof of `S7` (`PkModulusCheckSound`) when
    `deserialize_to_reduced_ring_element` omits `cond_subtract_3329`. -/
theorem disproof : ¬ PkModulusCheckSound validatePkMutant := by
  intro h
  have hnv := nonvacuous
  have hlt := ((h 1 13 0 (by omega) (by omega) (by omega)).mp hnv.1).1
  simp only [FIELD_MODULUS_NAT] at hlt
  omega

/-- Machine-checked `0 sorry` disproof of `S3` (`UnsignedRepSound`) for the
    omitted conditional subtraction `condSubIdentity`. -/
theorem disproof_cond_sub :
    ¬ UnsignedRepSound toUnsignedRepresentativeElem condSubIdentity := by
  intro h
  have hb := (h.2 3329 (by omega) (by omega)).2.1
  simp only [condSubIdentity, FIELD_MAX] at hb
  omega

end BugInjection.Mutants.ValidatePkSkipCondSub
