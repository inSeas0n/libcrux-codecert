import BugInjection

/-! Negative Control 4: Falsely asserts the `cond_subtract_3329`-omitting `validatePkMutant`
    rejects non-canonical `c0 = 3329` (`[1, 13, 0]`). MUST fail elaboration. -/
theorem neg_pk_skip_condsub_false :
    BugInjection.Mutants.ValidatePkSkipCondSub.validatePkMutant 1 13 0 = false := by
  decide
