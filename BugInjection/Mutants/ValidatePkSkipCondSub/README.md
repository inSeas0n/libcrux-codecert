# ValidatePkSkipCondSub (`libcrux-mut-validate-pk-skip-cond-sub`)

- **Category:** `Mutants`
- **Target Specification:** `PkModulusCheckSound & UnsignedRepSound`
- **Source Location:** `libcrux-ml-kem/src/serialize.rs:138` (`cryspen/libcrux@ba253df469`)
- **Upstream Commit Reference:** `synthetic-mutant-on-ba253df469`
- **Unified Rust Patch:** [`mutant_validate_pk_skip_cond_sub.diff`](../../patches/mutants/mutant_validate_pk_skip_cond_sub.diff) (`sha256: 1dd1186ae2b62e5b...`)

## Summary

Skipping cond_subtract_3329 in deserialize_to_reduced_ring_element defeats FIPS 203 §7.2 validate_public_key.

## Lean 4.37.0 Artifacts

- [`Witness.lean`](Witness.lean) — Mutant operator and minimal concrete counterexample.
- [`NonVacuity.lean`](NonVacuity.lean) — Kernel-checked precondition & clean-vs-mutant separation proof.
- [`Disproof.lean`](Disproof.lean) — Machine-checked `0 sorry` refutation of `PkModulusCheckSound & UnsignedRepSound`.
