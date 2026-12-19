# IncrementalStateOutOfRange (`libcrux-hist-ed223354be-state-bounds`)

- **Category:** `Historical`
- **Target Specification:** `IncrementalGuardSound`
- **Source Location:** `libcrux-ml-kem/src/ind_cca/incremental/types.rs:339-343` (`cryspen/libcrux@ba253df469`)
- **Upstream Commit Reference:** `ed223354be`
- **Unified Rust Patch:** [`revert_ed223354be_state_bounds.diff`](../../patches/historical/revert_ed223354be_state_bounds.diff) (`sha256: 88d73b4225d3e834...`)

## Summary

EncapsState::try_from_bytes omits i16s_in_range bounds check on r_as_ntt and error2.

## Lean 4.37.0 Artifacts

- [`Witness.lean`](Witness.lean) — Mutant operator and minimal concrete counterexample.
- [`NonVacuity.lean`](NonVacuity.lean) — Kernel-checked precondition & clean-vs-mutant separation proof.
- [`Disproof.lean`](Disproof.lean) — Machine-checked `0 sorry` refutation of `IncrementalGuardSound`.
