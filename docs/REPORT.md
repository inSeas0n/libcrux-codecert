# LibcruxCodeCert: Real-Code Formal Verification & Bug-Injection Disproof Suite for `cryspen/libcrux` ML-KEM

**Author:** Jordan D. Endres (Independent Researcher, ORCID `0009-0007-1081-324X`, [jordanendres.com](https://jordanendres.com))  
**Date:** December 19, 2026  
**Target:** `cryspen/libcrux` (`libcrux-ml-kem` v0.0.13, pinned commit `ba253df469d83ff57f7bf2b94a17547fbb49f862`, `Apache-2.0`, `#![deny(unsafe_code)]`)  
**Toolchain:** Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`) · Rust `cargo` (`#![forbid(unsafe_code)]`) · CPU-only (`0 B` GPU)

---

## Abstract

We present **LibcruxCodeCert**, a real-code formal verification and non-vacuity bug-injection
disproof campaign targeting the deployed Rust NIST FIPS 203 ML-KEM implementation in
`cryspen/libcrux` (`libcrux-ml-kem` v0.0.13) [1, 3]. Written entirely in Pure-`Init` Lean `4.37.0`
(`0` Mathlib, `0 sorry`, `0 native_decide`), the development proves **23** positive soundness,
integer-bounds, constant-time functional, and `PQSieveCert` LWE noise-margin bridge theorems
covering nine top-level security invariants (`S1`–`S9`), paired with a `BugInjection/` corpus of
**9** concrete vulnerabilities (**3** historical upstream incremental-API defects plus **6**
single-guard cryptographic/bounds mutants) backed by **13** machine-checked `0 sorry` Lean
disproofs and **9** executable unified Rust patches. All **36** curated headline theorems restated
in `Challenge.lean` replay cleanly across **5/5** independent Lean 4 kernels (`lean-kernel-challenge`,
`leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`), while an isolated `TemporaryDirectory()`
Rust CVE-reintroduction harness catches **9/9** injected patches with zero live-repository drift and
a `3.42%` Tier-1 human-audit trust boundary (`15.76%` combined Tier-1 + Tier-2 manual model).

---

## 1. Introduction & Verification Surface Scoping

Module-Lattice-Based Key-Encapsulation Mechanism (ML-KEM), standardized in NIST FIPS 203 [1] and
derived from CRYSTALS-Kyber [2], relies on tightly coupled fixed-width signed modular arithmetic
over $\mathbb{Z}_q[X]/(X^{256}+1)$ with $q = 3329$, Number Theoretic Transform (NTT) butterflies,
constant-time Barrett [6] and Montgomery [5] reductions, lossy ciphertext compression/decompression,
12-bit canonical public-key modulus checks, and constant-time Fujisaki-Okamoto (FO) implicit
rejection [4]. Cryspen's `libcrux` verifies parts of its Rust ML-KEM crate via `hax` extraction
to F* [3]. Here we construct an independent, Pure-`Init` Lean `4.37.0` verification and
bug-injection falsification suite for `libcrux-ml-kem@ba253df469`.

Using deterministic scoping (`scripts/pack_1m.py` -> `artifacts/pack_1m_manifest.json`), we scoped
`83` files (`268,020` estimated tokens, strictly within the `500,000`-token budget) and SHA-256-pinned
`20` core Rust modules in `artifacts/upstream_pin.json` spanning `vector/portable/{arithmetic,compress,ntt,serialize}.rs`,
`ntt.rs`, `invert_ntt.rs`, `sampling.rs`, `constant_time_ops.rs`, `ind_cca.rs`, and
`ind_cca/incremental/types.rs`.

---

## 2. Formalized Security Invariants (`S1`–`S9`) & Headline Theorems

The Tier-1 human-audited security specification (`LibcruxCodeCert/Spec/SecuritySpec.lean`, `72` code
LOC) defines nine predicates verified against our Pure-`Init` operational model (`260` code LOC):

| ID | Predicate | Upstream Rust Anchor | Headline Theorem(s) | Key Machine-Checked Guarantee |
|---|---|---|---|---|
| **S1** | `BarrettReduceSound` | `vector/portable/arithmetic.rs:263` | `barrett_reduce_sound`, `barrett_overflow_cliff_at_31626` | For `|v| <= 28296`, `qProd` fits `i16`, `|r| <= 3328`, `r ≡ v (mod 3329)`; exact `i16` cliff at `±31625 / ±31626` (zero-axiom). |
| **S2** | `MontgomeryReduceSound` | `vector/portable/arithmetic.rs:359` | `montgomery_exact_identity`, `montgomery_reduce_sound`, `montgomery_multiply_fe_by_fer_sound`, `montgomery_domain_constants_sound` | Exact identity `65536·r = v - kLow·3329` [5], `|r| <= 4993` (and `<= 3328` on half-range), `128·1441·R^{-1} ≡ R (mod q)`. |
| **S3** | `UnsignedRepSound` | `vector/portable/arithmetic.rs:219, 528` | `unsigned_rep_and_cond_sub_sound` | Maps `[-3328, 3328]` and `[0, 4095]` canonically into `[0, 3328]` preserving residue mod `3329`. |
| **S4** | `CompressSound` | `vector/portable/compress.rs:31, 112` | `compress_message_coefficient_exact`, `compress_sound`, `pqsieve_mlkem_lwe_norm_bridge` | Constant-time multiplier `10321340 / 2^35` matches FIPS 203 Eq. (4.7) [1] for every `fe < 3329` and `d ∈ {1, 4, 5, 10, 11}` via exact rational sandwich. |
| **S5** | `DecompressSound` | `vector/portable/compress.rs:257, 304` | `decompress_sound`, `compress_decompress_roundtrip_and_distortion` | Matches FIPS 203 Eq. (4.8) [1], fits `i32`, satisfies `modDistQ <= ceil(q / 2^{d+1})`, and bridges `d=4` (`105`) + `d=10` (`2`) `< 832` (`< q/4`) for `PQSieveCert` LWE margins. |
| **S6** | `NttCoreSound` | `vector/portable/ntt.rs`, `ntt.rs`, `invert_ntt.rs` | `zetas_table_exact_and_bounded`, `inv_ntt_butterfly_sound`, `ntt_multiply_binomials_sound`, `ntt_7layer_bounds_sound`, `ntt_core_sound` | All 128 `ZETAS_TIMES_MONTGOMERY_R` exact and in `[-1664, 1664]`; forward/inverse butterflies and binomial basecase `Z_q[X]/(X^2 - zeta)` overflow-free and congruent. |
| **S7** | `PkModulusCheckSound` | `vector/portable/serialize.rs:598-672`, `serialize.rs:128`, `ind_cca.rs:137` | `serialize12_deserialize12_bijection`, `validate_pk_modulus_check_sound`, `rej_sample_triple_sound` | Exact `ByteEncode_12`/`ByteDecode_12` bijection; `validate_public_key` re-serialize trick equals `c0 < 3329 ∧ c1 < 3329`; rejection sampling keeps `< 3329`. |
| **S8** | `CtFoSelectSound` | `constant_time_ops.rs:20-258` | `ct_inz_sound`, `ct_compare_select_sound` | Algebraic proof over `UInt16` that `ct_inz` is exact (`0` iff `0` else `1`) and constant-time FO [4] select returns `lhsS` iff ciphertexts match else `rhsS`. |
| **S9** | `IncrementalGuardSound` | `ind_cca/incremental/types.rs:68-92, 325-430, 577-636` | `incremental_guard_sound` | Upstream hardening (`ed223354be`, `76d020612c`) enforces `pk2 < 3329`, `|sk| <= 3328`, `0 <= A <= 3328`, `H(ek)` match, and `EncapsState` bounds. |

### 2.1 Upstream Specification-Tightness Finding (Non-Exploitable)

While all nine security invariants hold on `ba253df469` (**0 unpatched live security vulnerabilities**),
`ntt_7layer_bounds_sound` and `barrett_overflow_cliff_at_31626` uncover a subtle contract-tightness
gap in upstream `ntt.rs:29, 322-345`:

- Upstream's `hax_lib::fstar::verification_status(lax)` precondition on
  `ntt_binomially_sampled_ring_element` allows `|re| <= 7`, which grows after Layer 7 (`±1600`) to
  `7 + 7·1600 = 11,207` and after 6 remaining Montgomery-butterfly layers (`+3328` each) to
  `11,207 + 6·3328 = 31,175 > 28,296`, exceeding `barrett_reduce`'s documented precondition
  `28,296` (`vector/portable/arithmetic.rs:260`).
- We prove why no runtime overflow occurs: (a) actual centered binomial sampling (`eta <= 3`) starts
  at `|re| <= 3`, reaching `4,803 + 6·3328 = 24,771 <= 28,296`; and (b) the exact `i16` overflow
  cliff in `quotient * 3329` inside `barrett_reduce_element` is `±31,626` (`|v| <= 31,625` still
  produces `|qProd| <= 29,961 <= 32,767`), so even the loose `31,175` bound cannot overflow `i16`.

---

## 3. Non-Vacuity `BugInjection/` Corpus & Isolated CVE-Reintroduction Gate

To prove that our specifications and Rust harness are non-vacuous, we constructed **9** concrete
vulnerability injections (`3` historical upstream commits reverted + `6` realistic single-guard
mutants), each equipped with Lean `Witness.lean` + `NonVacuity.lean` + `Disproof.lean` (`0 sorry`),
a unified Rust `.diff` patch under `BugInjection/patches/`, and a dedicated `#![forbid(unsafe_code)]`
Rust regression gate in `harness/tests/differential_and_bugs.rs`:

| ID | Category | Upstream Anchor | Injected Defect | Mathematical Witness | Rust Gate & Result |
|---|---|---|---|---|---|
| **H1** | Historical | `types.rs:420` (`ed223354be`) | Revert `pk2` modulus check in `PublicKey2::try_from` | `c0 = 3329` accepted | `PASS_BUG_CAUGHT` (`WITNESS_INCREMENTAL_PK2_NON_CANONICAL`) |
| **H2** | Historical | `types.rs:339` (`ed223354be`) | Revert `EncapsState::try_from_bytes` range checks | `r_as_ntt[0] = 32767` / `3329`, `e2[0] = 3` | `PASS_BUG_CAUGHT` (`WITNESS_INCREMENTAL_STATE_OUT_OF_RANGE`) |
| **H3** | Historical | `types.rs:607` (`76d020612c`) | Revert `pk1.hash == H(ek)` check in `KeyPair::from_bytes` | Corrupted `pk1.hash` byte accepted | `PASS_BUG_CAUGHT` (`WITNESS_INCREMENTAL_UNCHECKED_PK_HASH`) |
| **M1** | Mutant | `arithmetic.rs:264` | Drop `+(BARRETT_R >> 1)` rounding bias [6] | `v = -3329 -> +3329 > 3328` (`sk` `seed_id=0, poly=2, idx=92`) | `PASS_BUG_CAUGHT` (`WITNESS_BARRETT_ROUNDING_BIAS`) |
| **M2** | Mutant | `arithmetic.rs:366` | Replace `q^{-1} mod 2^{16}` `62209` with `-q^{-1} = 3327` [5] | Breaks both `S2` and `S6` (`v = 1`) | `PASS_BUG_CAUGHT` (`WITNESS_MONTGOMERY_NEGATED_QINV`) |
| **M3** | Mutant | `compress.rs:124` | Off-by-one `+1664 -> +1665` in `Compress_d` | Unique 1-in-3,329 witness `(d=4, fe=104)` (zero-axiom) | `PASS_BUG_CAUGHT` (`WITNESS_COMPRESS_ROUNDING_OFF_BY_ONE`) |
| **M4** | Mutant | `compress.rs:349` | Drop `+(1 << d)` half-rounding in `Decompress_d` | `(d=4, y=8) -> 1664 ≠ 1665`; NTT annihilator in `decapsulate` | `PASS_BUG_CAUGHT` (`WITNESS_DECOMPRESS_DROP_ROUNDING`) |
| **M5** | Mutant | `constant_time_ops.rs:176` | Swap `mask` and `!mask` in `select_ct` | Equal ciphertexts select rejection secret | `PASS_BUG_CAUGHT` (`WITNESS_CT_SELECT_INVERTED_MASK`) |
| **M6** | Mutant | `serialize.rs:138` | Skip `cond_subtract_3329` in `deserialize_to_reduced_ring_element` | `c0 = 3329` accepted (breaks both `S7` and `S3`) | `PASS_BUG_CAUGHT` (`WITNESS_VALIDATE_PK_SKIP_COND_SUB`) |

Two notable testing insights emerged during isolated `rc trust-audit cve-reintro` execution:

1. **Barrett Rounding Bias & Non-Canonical Secret Keys (`M1`):** Dropping `+(BARRETT_R >> 1)` leaves
   non-multiples of `3329` congruent mod `3329` inside `[0, 3328]` after `to_unsigned_representative`,
   producing a real silent-pass mirage if a harness hashes only `pk`/`ct`/`ss`. However, on negative
   multiples of `q` (`-3329·k`), `barrett_reduce` outputs `+3329`, which `to_unsigned_representative`
   preserves as non-canonical `3329 >= q` directly inside `kp.sk()` — deterministically caught at
   `seed_id = 0, poly = 2, idx = 92`.
2. **NTT-Domain Algebraic Annihilator for `Decompress_10` (`M4`):** Because `ML-KEM-768` honest
   decapsulation tolerates small noise perturbations (`2^{-164}` failure rate), dropping `-0.5`
   rounding in `Decompress_10` does not fail honest ciphertexts. Constructing the valid private key
   $`s' = s + (\widehat{u}_1, -\widehat{u}_0, 0)`$ exploits commutativity of NTT binomial
   multiplication so $`(s')^\top \widehat{u}_{\text{clean}} = s^\top \widehat{u}_{\text{clean}}`$
   identically on clean FIPS 203 `Decompress_10`, while any `M4` divergence yields pseudorandom
   noise and triggers FO implicit rejection.

---

## 4. Verification Receipts, Trust Boundary & Reproducibility

- **5-Kernel Palomar Replay:** `agy-verify publish-audit --repos libcrux-codecert --check-staging-meta --check-ux --paranoid --palomar-ready --pretty`
  passes **5/5** kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`,
  `nanoda_bin`) on all **36/36** `Challenge.lean` theorems (`comparator_hash = e4d71bf18a918733bfb185db4c0739035273dbea4297c1540b76b3e01a2c9e81`).
- **Negative Controls:** All **5/5** false conjectures in `neg/` fail Lean `4.37.0` elaboration with
  exit code `1`.
- **Trust Boundary (`docs/TRUSTED_BASE.md`):** Tier-1 human-audit trust boundary is **`3.4172%`**
  (`72 / 2,107` code LOC `<= 5.00%`; `0` Rust `unsafe`, `0` C FFI, `0` forbidden Lean primitives;
  review packet `2,588 B <= 8,192 B`). Combined Tier-1 + Tier-2 manual Rust-to-Lean transcription
  surface is **`15.76%`** (`332 / 2,107` LOC; disjoint machine-verified Lean proof surface
  `1,407 / 2,107` = `66.78%` + safe Rust harness `368 / 2,107` = `17.47%`). External
  `rc trust-audit boundary` reports `PASS_BOUNDARY_WITHIN_BUDGET` (`beta_audit = 0.0000%`, `0`
  unsafe, `0` sorry across `50` files / `3,077` LOC).
- **Verified Conference Notebook:** **37** machine-verified receipts (`36` `lean_kernel` + `1`
  `exact_test_pass`) deposited into `rc conference deposit --campaign-id libcrux-codecert`; `2/2`
  unverified controls rejected (`REJECT_UNVERIFIED_CLAIM`); campaign-scoped digest `3,515 B`
  (`6,061 B` raw `<= 6,144 B`).

---

## References

1. National Institute of Standards and Technology (G. Alagic, Q. Dang, D. Moody, A. Robinson, H. Silberg, and D. Smith-Tone), *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, Federal Information Processing Standards Publication 203 (FIPS PUB 203), August 13, 2024. DOI: [10.6028/NIST.FIPS.203](https://doi.org/10.6028/NIST.FIPS.203)
2. J. W. Bos, L. Ducas, E. Kiltz, T. Lepoint, V. Lyubashevsky, J. M. Schanck, P. Schwabe, G. Seiler, and D. Stehlé, *CRYSTALS - Kyber: A CCA-Secure Module-Lattice-Based KEM*, in *2018 IEEE European Symposium on Security and Privacy (EuroS&P)*, pp. 353–367, IEEE, 2018. DOI: [10.1109/EuroSP.2018.00032](https://doi.org/10.1109/EuroSP.2018.00032)
3. K. Bhargavan, M. Buyse, L. Franceschino, L. L. Hansen, F. Kiefer, J. Schneider-Bensch, and B. Spitters, *hax: Verifying Security-Critical Rust Software Using Multiple Provers*, in *Verified Software. Theories, Tools, and Experiments (VSTTE 2024)*, Lecture Notes in Computer Science, vol. 15525, pp. 96–119, Springer, 2025. DOI: [10.1007/978-3-031-86695-1_7](https://doi.org/10.1007/978-3-031-86695-1_7)
4. D. Hofheinz, K. Hövelmanns, and E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto Transformation*, in *Theory of Cryptography (TCC 2017)*, Lecture Notes in Computer Science, vol. 10677, pp. 341–371, Springer, 2017. DOI: [10.1007/978-3-319-70500-2_12](https://doi.org/10.1007/978-3-319-70500-2_12)
5. P. L. Montgomery, *Modular Multiplication Without Trial Division*, *Mathematics of Computation*, vol. 44, no. 170, pp. 519–521, 1985. DOI: [10.1090/S0025-5718-1985-0777282-X](https://doi.org/10.1090/S0025-5718-1985-0777282-X)
6. P. Barrett, *Implementing the Rivest Shamir and Adleman Public Key Encryption Algorithm on a Standard Digital Signal Processor*, in *Advances in Cryptology — CRYPTO '86*, Lecture Notes in Computer Science, vol. 263, pp. 311–323, Springer, 1987. DOI: [10.1007/3-540-47721-7_24](https://doi.org/10.1007/3-540-47721-7_24)

---

*Attribution & Non-Affiliation: Independent research by Jordan D. Endres (ORCID `0009-0007-1081-324X`)
with AI assistance from Gemini 4 Neon xHigh; all proofs, disproofs, and Rust checks were
independently machine-verified. Not affiliated with, endorsed by, sponsored by, or officially
connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.*
