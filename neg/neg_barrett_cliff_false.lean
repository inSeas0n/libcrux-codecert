import LibcruxCodeCert

/-! Negative Control 1: Falsely asserts Barrett `qProd` fits in `i16` at `v = 31626`.
    MUST fail Lean 4.37.0 elaboration (`quotient = 10`, `10 * 3329 = 33290 > 32767`). -/
theorem neg_barrett_cliff_false :
    LibcruxCodeCert.Spec.fitsI16 (LibcruxCodeCert.Spec.barrettReduceTrace 31626).qProd := by
  decide
