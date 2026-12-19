# DecompressDropHalfRounding (`libcrux-mut-decompress-drop-rounding`)

- **Category:** `Mutants`
- **Target Specification:** `DecompressSound`
- **Source Location:** `libcrux-ml-kem/src/vector/portable/compress.rs:349` (`cryspen/libcrux@ba253df469`)
- **Upstream Commit Reference:** `synthetic-mutant-on-ba253df469`
- **Unified Rust Patch:** [`mutant_decompress_drop_rounding.diff`](../../patches/mutants/mutant_decompress_drop_rounding.diff) (`sha256: cca782a455d55eaf...`)

## Summary

Dropping +(1 << COEFFICIENT_BITS) in decompress_ciphertext_coefficient turns FIPS 203 rounding into truncation.

## Lean 4.37.0 Artifacts

- [`Witness.lean`](Witness.lean) — Mutant operator and minimal concrete counterexample.
- [`NonVacuity.lean`](NonVacuity.lean) — Kernel-checked precondition & clean-vs-mutant separation proof.
- [`Disproof.lean`](Disproof.lean) — Machine-checked `0 sorry` refutation of `DecompressSound`.
