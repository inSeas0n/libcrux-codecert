# CompressRoundingOffByOne (`libcrux-mut-compress-rounding-off-by-one`)

- **Category:** `Mutants`
- **Target Specification:** `CompressSound`
- **Source Location:** `libcrux-ml-kem/src/vector/portable/compress.rs:124` (`cryspen/libcrux@ba253df469`)
- **Upstream Commit Reference:** `synthetic-mutant-on-ba253df469`
- **Unified Rust Patch:** [`mutant_compress_rounding_off_by_one.diff`](../../patches/mutants/mutant_compress_rounding_off_by_one.diff) (`sha256: f4bd70788e7dd005...`)

## Summary

Mutating +1664 to +1665 in compress_ciphertext_coefficient fails on unique 1-in-3329 witness fe=104 (d=4).

## Lean 4.37.0 Artifacts

- [`Witness.lean`](Witness.lean) — Mutant operator and minimal concrete counterexample.
- [`NonVacuity.lean`](NonVacuity.lean) — Kernel-checked precondition & clean-vs-mutant separation proof.
- [`Disproof.lean`](Disproof.lean) — Machine-checked `0 sorry` refutation of `CompressSound`.
