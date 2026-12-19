import BugInjection

/-! Negative Control 2: Falsely asserts the `+1665` compression mutant agrees with
    FIPS 203 `Compress_4(104)` (`mutant = 1 ≠ 0`). MUST fail elaboration. -/
theorem neg_compress_1665_false :
    BugInjection.Mutants.CompressRoundingOffByOne.compressCtMutant 4 104 =
      LibcruxCodeCert.Spec.fipsCompress 4 104 := by
  decide
