# BarrettRoundingBiasDrop (`libcrux-mut-barrett-rounding-bias`)

- **Category:** `Mutants`
- **Target Specification:** `BarrettReduceSound`
- **Source Location:** `libcrux-ml-kem/src/vector/portable/arithmetic.rs:264` (`cryspen/libcrux@ba253df469`)
- **Upstream Commit Reference:** `synthetic-mutant-on-ba253df469`
- **Unified Rust Patch:** [`mutant_barrett_rounding_bias.diff`](../../patches/mutants/mutant_barrett_rounding_bias.diff) (`sha256: 40ce571b9fa00f37...`)

## Summary

Dropping +(BARRETT_R >> 1) in barrett_reduce_element yields out-of-range +3329 on v = -3329.

## Lean 4.37.0 Artifacts

- [`Witness.lean`](Witness.lean) — Mutant operator and minimal concrete counterexample.
- [`NonVacuity.lean`](NonVacuity.lean) — Kernel-checked precondition & clean-vs-mutant separation proof.
- [`Disproof.lean`](Disproof.lean) — Machine-checked `0 sorry` refutation of `BarrettReduceSound`.
