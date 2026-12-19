import BugInjection.Mutants.CompressRoundingOffByOne.Witness

namespace BugInjection.Mutants.CompressRoundingOffByOne

open LibcruxCodeCert.Spec

theorem nonvacuous :
    ValidCiphertextBits witnessD ∧
    witnessFe < FIELD_MODULUS_NAT ∧
    compressCtMutant witnessD witnessFe = 1 ∧
    fipsCompress witnessD witnessFe = 0 ∧
    compressCiphertextCoefficient witnessD witnessFe = 0 := by
  refine ⟨Or.inl rfl, by decide, by decide, by decide, by decide⟩

end BugInjection.Mutants.CompressRoundingOffByOne
