import BugInjection.Historical.IncrementalPk2NonCanonical.NonVacuity

namespace BugInjection.Historical.IncrementalPk2NonCanonical

open LibcruxCodeCert.Spec

/-- Machine-checked `0 sorry` disproof of `S9` (`IncrementalGuardSound`)
    when `PublicKey2::try_from` omits `coefficients_below_q` (reverting `ed223354be`). -/
theorem disproof :
    ¬ IncrementalGuardSound mutantValidateKp validateEncapsState := by
  intro h
  have hnv := nonvacuous
  have hres := h.1 witnessKp hnv.1 hnv.2.1 hnv.2.2.1 hnv.2.2.2.1
  have hmem : (1, 13, 0) ∈ witnessKp.pk2Triples := by simp [witnessKp]
  have hlt := (hres.1 (1, 13, 0) hmem).1
  simp only [FIELD_MODULUS_NAT] at hlt
  omega

end BugInjection.Historical.IncrementalPk2NonCanonical
