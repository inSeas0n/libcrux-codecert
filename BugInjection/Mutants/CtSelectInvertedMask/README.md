# CtSelectInvertedMask (`libcrux-mut-ct-select-inverted-mask`)

- **Category:** `Mutants`
- **Target Specification:** `CtFoSelectSound`
- **Source Location:** `libcrux-ml-kem/src/constant_time_ops.rs:176` (`cryspen/libcrux@ba253df469`)
- **Upstream Commit Reference:** `synthetic-mutant-on-ba253df469`
- **Unified Rust Patch:** [`mutant_ct_select_inverted_mask.diff`](../../patches/mutants/mutant_ct_select_inverted_mask.diff) (`sha256: ee10585d654a091f...`)

## Summary

Inverting bitwise mask in select_ct returns rejection secret on valid ciphertexts and leaks secret on invalid ones.

## Lean 4.37.0 Artifacts

- [`Witness.lean`](Witness.lean) — Mutant operator and minimal concrete counterexample.
- [`NonVacuity.lean`](NonVacuity.lean) — Kernel-checked precondition & clean-vs-mutant separation proof.
- [`Disproof.lean`](Disproof.lean) — Machine-checked `0 sorry` refutation of `CtFoSelectSound`.
