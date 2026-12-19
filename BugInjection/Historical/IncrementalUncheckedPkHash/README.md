# IncrementalUncheckedPkHash (`libcrux-hist-76d020612c-kp-pk-hash`)

- **Category:** `Historical`
- **Target Specification:** `IncrementalGuardSound`
- **Source Location:** `libcrux-ml-kem/src/ind_cca/incremental/types.rs:607-609` (`cryspen/libcrux@ba253df469`)
- **Upstream Commit Reference:** `76d020612c`
- **Unified Rust Patch:** [`revert_76d020612c_kp_pk_hash.diff`](../../patches/historical/revert_76d020612c_kp_pk_hash.diff) (`sha256: 6c5f1c868325fe88...`)

## Summary

KeyPair::from_bytes omits FIPS 203 §7.3 H(pk2 || seed) == pk1.hash consistency check.

## Lean 4.37.0 Artifacts

- [`Witness.lean`](Witness.lean) — Mutant operator and minimal concrete counterexample.
- [`NonVacuity.lean`](NonVacuity.lean) — Kernel-checked precondition & clean-vs-mutant separation proof.
- [`Disproof.lean`](Disproof.lean) — Machine-checked `0 sorry` refutation of `IncrementalGuardSound`.
