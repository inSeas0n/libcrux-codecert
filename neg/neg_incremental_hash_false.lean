import BugInjection

/-! Negative Control 5: Falsely asserts the `76d020612c`-reverted incremental keypair
    validator rejects a mismatched public-key hash witness. MUST fail elaboration. -/
theorem neg_incremental_hash_false :
    BugInjection.Historical.IncrementalUncheckedPkHash.mutantValidateKp
      BugInjection.Historical.IncrementalUncheckedPkHash.witnessKp = false := by
  decide
