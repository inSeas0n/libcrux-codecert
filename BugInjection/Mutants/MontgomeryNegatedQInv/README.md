# MontgomeryNegatedQInv (`libcrux-mut-montgomery-negated-qinv`)

- **Category:** `Mutants`
- **Target Specification:** `MontgomeryReduceSound & NttCoreSound`
- **Source Location:** `libcrux-ml-kem/src/vector/portable/arithmetic.rs:366` (`cryspen/libcrux@ba253df469`)
- **Upstream Commit Reference:** `synthetic-mutant-on-ba253df469`
- **Unified Rust Patch:** [`mutant_montgomery_negated_qinv.diff`](../../patches/mutants/mutant_montgomery_negated_qinv.diff) (`sha256: 17fa00abc5cb182b...`)

## Summary

Replacing q^{-1} mod 2^16 = 62209 with negated 3327 breaks Montgomery reduction and NTT algebra.

## Lean 4.37.0 Artifacts

- [`Witness.lean`](Witness.lean) — Mutant operator and minimal concrete counterexample.
- [`NonVacuity.lean`](NonVacuity.lean) — Kernel-checked precondition & clean-vs-mutant separation proof.
- [`Disproof.lean`](Disproof.lean) — Machine-checked `0 sorry` refutation of `MontgomeryReduceSound & NttCoreSound`.
