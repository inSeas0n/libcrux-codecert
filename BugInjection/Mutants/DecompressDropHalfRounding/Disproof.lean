import BugInjection.Mutants.DecompressDropHalfRounding.NonVacuity

namespace BugInjection.Mutants.DecompressDropHalfRounding

open LibcruxCodeCert.Spec

/-- Machine-checked `0 sorry` disproof of `S5` (`DecompressSound`) when half-LSB
    rounding `+ (1 << COEFFICIENT_BITS)` is omitted. -/
theorem disproof :
    ¬ DecompressSound decompress1Elem decompressCtMutant := by
  intro h
  have hnv := nonvacuous
  have heq := (h.2 witnessD witnessY hnv.1 hnv.2.1).1
  rw [hnv.2.2.1, hnv.2.2.2] at heq
  omega

end BugInjection.Mutants.DecompressDropHalfRounding
