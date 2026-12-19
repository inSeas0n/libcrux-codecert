import BugInjection.Mutants.DecompressDropHalfRounding.Witness

namespace BugInjection.Mutants.DecompressDropHalfRounding

open LibcruxCodeCert.Spec

theorem nonvacuous :
    ValidCiphertextBits witnessD ∧
    witnessY < 2 ^ witnessD ∧
    decompressCtMutant witnessD witnessY = 1664 ∧
    fipsDecompress witnessD witnessY = 1665 := by
  exact ⟨Or.inl rfl, by decide, by decide, by decide⟩

end BugInjection.Mutants.DecompressDropHalfRounding
