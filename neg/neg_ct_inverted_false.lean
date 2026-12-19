import BugInjection

/-! Negative Control 3: Falsely asserts the inverted-mask `select_ct` mutant returns
    `lhsS` on matching ciphertexts. MUST fail elaboration. -/
theorem neg_ct_inverted_false :
    BugInjection.Mutants.CtSelectInvertedMask.ctCompareSelectMutant [7] [7] [170] [85] = [170] := by
  decide
