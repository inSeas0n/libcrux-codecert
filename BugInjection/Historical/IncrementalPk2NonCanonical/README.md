# IncrementalPk2NonCanonical (`libcrux-hist-ed223354be-pk2-non-canonical`)

- **Category:** `Historical`
- **Target Specification:** `IncrementalGuardSound`
- **Source Location:** `libcrux-ml-kem/src/ind_cca/incremental/types.rs:420-422` (`cryspen/libcrux@ba253df469`)
- **Upstream Commit Reference:** `ed223354be`
- **Unified Rust Patch:** [`revert_ed223354be_pk2_modulus_check.diff`](../../patches/historical/revert_ed223354be_pk2_modulus_check.diff) (`sha256: f4dd041c247aa140...`)

## Summary

PublicKey2::try_from omits FIPS 203 §7.2 coefficients_below_q modulus check.

## Lean 4.37.0 Artifacts

- [`Witness.lean`](Witness.lean) — Mutant operator and minimal concrete counterexample.
- [`NonVacuity.lean`](NonVacuity.lean) — Kernel-checked precondition & clean-vs-mutant separation proof.
- [`Disproof.lean`](Disproof.lean) — Machine-checked `0 sorry` refutation of `IncrementalGuardSound`.
