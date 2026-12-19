# Trusted Computing Base & Faithfulness Audit (`LibcruxCodeCert`)

This document provides an honest, two-tier accounting of every unverified assumption separating our
machine-checked Pure-`Init` Lean 4.37.0 theorems from the deployed Rust crate
`cryspen/libcrux` (`libcrux-ml-kem` v0.0.13, commit `ba253df469d83ff57f7bf2b94a17547fbb49f862`).

## 1. Two-Tier Trust-Boundary Accounting (Disjoint Partition)

The four disjoint source strata below sum strictly to **`2,107 / 2,107` code LOC (`100.0000%`)**
across `47` scanned `.lean` and `.rs` files (`artifacts/trust_boundary_report.json`):

| Disjoint Stratum / Metric | Scope | Measured LOC / Total | Ratio | Gate / Notes |
|---|---|---:|---:|---|
| **Tier-1 Human-Audit Trust Boundary (`beta_audit`)** | `LibcruxCodeCert/Spec/SecuritySpec.lean` (`S1`–`S9`) + Rust `unsafe` (`0`) + C FFI (`0`) + forbidden Lean (`0`) | `72 / 2,107` | **`3.4172%`** | **PASS** (`<= 5.00%`; `2,588 B <= 8 KiB` review packet) |
| **Tier-2 Manual Operational Model Surface** | `LibcruxCodeCert/Spec/{Constants,Arithmetic,Compress,Ntt,SerializeAndCt}.lean` (manual Rust-to-Lean transcription) | `260 / 2,107` | `12.3398%` | Cross-checked via 9/9 isolated Rust `BugInjection/` patches & 11/11 Rust differential tests |
| **Disjoint Machine-Verified Lean Proof Surface** | `Proofs/`, `Theorems.lean`, `Challenge.lean`, `BugInjection/`, `LibcruxCodeCert.lean` (`0 sorry`, `0 native_decide`, `0` Mathlib) | `1,407 / 2,107` | `66.7774%` | Independently replayed across 5 Lean 4 kernels |
| **Safe Rust Harness Surface (`#![forbid(unsafe_code)]`)** | `harness/src/lib.rs`, `harness/tests/differential_and_bugs.rs` | `368 / 2,107` | `17.4656%` | Strictly `0` `unsafe` LOC |
| **Total Disjoint Code Surface** | `72 + 260 + 1,407 + 368` | **`2,107 / 2,107`** | **`100.0000%`** | Zero double-counting across strata |
| *Combined Tier-1 + Tier-2 Manual Spec Surface* | *Tier-1 Security Specs (`72`) + Tier-2 Operational Model (`260`)* | *`332 / 2,107`* | ***`15.7570%`*** | *Honest full human-correspondence surface* |
| **`rc trust-audit boundary` (External CLI Scan)** | Repo scan excluding `third_party/`, `neg/` (`50` files incl. `.py`, `3,077` LOC: `1,739` Lean + `1,338` safe host) | `0 / 3,077` | `0.0000%` | **PASS** (`0` `unsafe`, `0` `sorry`, `0` critical holes) |

> **Why report both Tier-1 (`3.42%`) and Combined Tier-1 + Tier-2 (`15.76%`)?**
> `SecuritySpec.lean` (`72` LOC) states *what* security properties (`S1`–`S9`) must hold, while the
> five Tier-2 model files (`260` LOC) manually transcribe the Rust portable ML-KEM functions into
> Pure-`Init` Lean 4. Because `LibcruxCodeCert` does not use an automated Rust-to-Lean compiler
> (unlike Cryspen's `hax` F* extraction), a faithful audit must account for the `260`-LOC manual
> transcription gap alongside the `72`-LOC security specification. We mitigate transcription drift by
> (a) line-anchored side-by-side correspondence below, (b) `9/9` executable unified Rust `.diff`
> patches in `BugInjection/patches/` paired one-to-one with `0 sorry` Lean disproofs, and (c) an
> `11/11` `#![forbid(unsafe_code)]` Rust harness checking live `libcrux-ml-kem` behavior.

## 2. Line-Anchored Rust-to-Lean Correspondence (`ba253df469`)

Every pinned Rust file hash is recorded in [`artifacts/upstream_pin.json`](../artifacts/upstream_pin.json)
and scoped via [`artifacts/pack_1m_manifest.json`](../artifacts/pack_1m_manifest.json) (`83` files,
`268,020 / 500,000` estimated tokens). The five Tier-2 modules sum strictly to `65 + 47 + 33 + 49 + 66 = 260` LOC.

| Lean Spec Module | Tier | Code LOC | Upstream `libcrux-ml-kem/src/` Source & Anchors | Covered Invariant(s) |
|---|---:|---:|---|---|
| `LibcruxCodeCert/Spec/SecuritySpec.lean` | Tier-1 | 72 | Top-level mathematical predicates `S1`–`S9` (FIPS 203 + FO + incremental invariants) | `S1`–`S9` |
| `LibcruxCodeCert/Spec/Constants.lean` | Tier-2 | 65 | `constants.rs`, `vector/traits.rs:1-6`, `vector/portable/arithmetic.rs:19-25`, `polynomial.rs:3-26` (`ZETAS_TIMES_MONTGOMERY_R[128]` lines `3-17`, `zeta()` lines `19-26`) | `S1`, `S2`, `S6` |
| `LibcruxCodeCert/Spec/Arithmetic.lean` | Tier-2 | 47 | `vector/portable/arithmetic.rs:31-52, 219-246, 263-303, 359-466, 481-490, 528-552` | `S1`, `S2`, `S3` |
| `LibcruxCodeCert/Spec/Compress.lean` | Tier-2 | 33 | `vector/portable/compress.rs:31-98, 112-145, 257-291, 304-370` + FIPS 203 Eq. (4.7)–(4.8) | `S4`, `S5` |
| `LibcruxCodeCert/Spec/Ntt.lean` | Tier-2 | 49 | `vector/portable/ntt.rs:19-210, 311-438`, `ntt.rs:25-371`, `invert_ntt.rs:37-274`, `polynomial.rs:281-312, 361-407, 442-472` | `S6` |
| `LibcruxCodeCert/Spec/SerializeAndCt.lean` | Tier-2 | 66 | `vector/portable/serialize.rs:598-603, 665-672`, `serialize.rs:128-142`, `vector/portable/sampling.rs:8-33`, `constant_time_ops.rs:20-258`, `ind_cca.rs:137-175`, `ind_cca/incremental/types.rs:68-92, 325-430, 577-636` | `S7`, `S8`, `S9` |

## 3. Kernel, Axiom, and Tooling TCB

1. **Lean 4 Kernel Independence (`5 / 5` Kernels):** All `36` curated theorems in
   [`Challenge.lean`](../Challenge.lean) are checked by the Lean 4.37.0 kernel during `lake build`
   and independently exported and replayed across **5** kernels (`lean-kernel-challenge`,
   `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`) via `agy-verify`.
2. **Axiom Discipline:** Strictly `<= {propext, Classical.choice, Quot.sound}` (`2` zero-axiom
   theorems, `34` standard-axiom theorems; `0` `sorryAx`, `0` `native_decide`, `0` `bv_decide`,
   `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
3. **Out-of-Scope Boundaries (Explicitly Stated):**
   - **SIMD Backends (`simd128`/NEON, `simd256`/AVX2):** Only the portable Rust backend
     (`vector/portable/`) and shared `ind_cca`/`constant_time_ops`/`incremental` modules are
     formalized. Hardware vector intrinsics are outside this Lean proof scope.
   - **SHA3 / SHAKE / XOF (`libcrux-sha3`):** Treated as an opaque cryptographic hash/XOF oracle
     (`computedPkHash` in `S9`); Keccak permutation correctness is outside this campaign's scope.
   - **Microarchitectural Constant-Time Execution:** `S8` proves functional correctness of the
     branchless bit-twiddling masks (`ctInzU8`, `ctCompareSelect`), not LLVM codegen / CPU
     timing-leakage absence on concrete silicon.
   - **Rust Compiler (`rustc 1.100.1`) & `libcrux-secrets` Type Wrappers:** Trusted to preserve
     standard two's-complement `i16`/`i32`/`u8`/`u16`/`u32`/`u64` semantics as modeled in Lean.
