<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="LibcruxCodeCert v1.0.0: Real-Code Formal Verification and BugInjection Suite for cryspen/libcrux ML-KEM" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification](https://jordanendres.com/systems) · Related: [`zklut-frontier`](https://github.com/inSeas0n/zklut-frontier) · [`bpfcert-frontier`](https://github.com/inSeas0n/bpfcert-frontier) · [Agent Index](llms.txt) · [Security](SECURITY.md)
<!-- fleet:constellation:end -->

<p align="center">
  <a href="https://doi.org/10.5281/zenodo.25445364"><img alt="DOI 10.5281/zenodo.25445364" src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25445364-0F766E"></a>
  <img alt="Palomar 5/5 Kernels" src="https://img.shields.io/badge/Palomar-5%2F5_Kernels-00A859">
  <img alt="Lean 4.37.0 Pure-Init" src="https://img.shields.io/badge/Lean_4.37.0-60_Thms_%C2%B7_0_sorry-1A73E8">
  <img alt="License MIT" src="https://img.shields.io/badge/License-MIT_%2F_CC0--1.0-D97706">
</p>

# LibcruxCodeCert: Real-Code Formal Verification & Bug-Injection Disproof Suite for `cryspen/libcrux` ML-KEM

Pure-`Init` Lean 4 (`v4.37.0`, `0` Mathlib, `0 sorry`) real-code formal verification of the
deployed Rust post-quantum cryptography crate **`cryspen/libcrux` (`libcrux-ml-kem` v0.0.13)**,
pinned read-only at commit `ba253df469d83ff57f7bf2b94a17547fbb49f862` (`Apache-2.0`,
`#![deny(unsafe_code)]`), modeled on the `BugInjection/` and `comparator/` non-vacuity pattern of
`google-deepmind/code-verification` and aligned with the Palomar minimal-import `Challenge.lean`
convention (`arXiv:2611.21749`).

> **Upstream Audit Outcome:** All nine formalized security invariants (`S1`–`S9`) hold cleanly on
> upstream `ba253df469` (**0 unpatched live security vulnerabilities**). We formally prove one
> non-exploitable specification-tightness gap: upstream's `hax` `lax` contract on
> `ntt_binomially_sampled_ring_element` (`ntt.rs:29, 322-345`, `|re| <= 7`) reaches `31,175 > 28,296`
> (above `barrett_reduce`'s precondition `28,296`, still below the exact `i16` overflow cliff
> `±31,626`), while actual CBD sampling (`eta <= 3`) stays at `24,771 <= 28,296`.

## Key Verified Results

| Gate | Measured Result | Artifact |
|---|---|---|
| **Lean 4.37.0 Positive + Disproof Build** | **97 / 97** Lake jobs (`45` positive modules, `60` thms: `38` positive + `22` disproofs, `0 sorry`) | `lake build` |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **36 / 36** curated thms (`2` zero-axiom, `34` standard) | [`comparator.json`](comparator.json) · [`Challenge.lean`](Challenge.lean) |
| **Machine-Checked `BugInjection/` Disproofs** | **9 / 9 vulnerabilities** (**13** `0 sorry` disproofs): **3** Historical incremental reverts + **6** cryptographic/bounds Mutants (`M1`–`M6`) | [`BugInjection/README.md`](BugInjection/README.md) |
| **Isolated Rust CVE-Reintroduction Gate** | **9 / 9 `PASS_BUG_CAUGHT`** in disposable `TemporaryDirectory()` (`live_repo_unchanged = true`) | [`cve_reintro_report.json`](artifacts/cve_reintro_report.json) |
| **Zero-Unsafe Rust Differential Harness** | **11 / 11 pass** (`#![forbid(unsafe_code)]`, ML-KEM-512/768/1024 + incremental + NTT `Decompress_10` annihilator + `sk < 3329`) | [`differential_and_bugs.rs`](harness/tests/differential_and_bugs.rs) |
| **Tier-1 Human-Audit Trust Boundary** | **`3.4172%`** (`72 / 2,107` LOC `<= 5.00%`: `SecuritySpec.lean`, `0` Rust `unsafe`, `0` forbidden Lean; Tier-1 + Tier-2 = `15.76%`) | [`human_review_packet.md`](artifacts/human_review_packet.md) |
| **Negative Controls & Conference Notebook** | **5 / 5** `neg/` controls fail elaboration (`rc = 1`); **37** verified deposits (`2 / 2` unverified rejected) | [`neg/`](neg/) · [`conference_deposit_summary.json`](artifacts/conference_deposit_summary.json) |

## Repository Structure

```text
libcrux-codecert/
├── Challenge.lean                 # Palomar minimal-import restatement (S1-S9 by rfl) + 36 #guard_msgs axiom pins
├── LibcruxCodeCert.lean           # Root Lake barrel (LibcruxCodeCert.Theorems + BugInjection.All)
├── LibcruxCodeCert/
│   ├── Spec/                      # SecuritySpec.lean (Tier-1 72 LOC) + Constants, Arithmetic, Compress, Ntt, SerializeAndCt
│   ├── Proofs/                    # ArithmeticProofs, CompressProofs, NttProofs, SerializeAndCtProofs
│   └── Theorems.lean              # 23 curated positive theorems barrel
├── BugInjection/
│   ├── Historical/                # 3 historical upstream incremental reverts (H1-H3: ed223354be, 76d020612c)
│   ├── Mutants/                   # 6 cryptographic/bounds mutants (M1-M6: Barrett, Montgomery, Compress, Decompress, CT, PK)
│   ├── Proofs/                    # HistoricalDisproofs.lean, MutantDisproofs.lean
│   └── patches/                   # 9 verified unified Rust .diff patches against cryspen/libcrux@ba253df469
├── comparator/                    # DeepMind-style libcrux_mlkem.json + README.md
├── comparator.json                # Palomar manifest (palomar-comparator-v1) + 5-kernel receipt
├── formalization.yaml             # Formalization metadata (v0.4)
├── neg/                           # 5 failing Lean negative controls
├── harness/                       # #![forbid(unsafe_code)] Rust differential + BugInjection regression harness
├── scripts/                       # pack_1m.py (<= 500k token scoper) + trust_audit.py (boundary, cve-reintro, self-test)
├── artifacts/                     # Receipts, trust boundary report, <= 8 KiB review packet, upstream pin, citations
├── docs/                          # REPORT.md (verified references), TRUSTED_BASE.md (Tier-1 + Tier-2 TCB)
├── tests/test_libcrux_codecert.py # End-to-end automated pytest verification suite
└── third_party/                   # Read-only gitignored shallow clone of cryspen/libcrux@ba253df469
```

## Quick Local Verification

```powershell
# Run from the repository root (`libcrux-codecert/`)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
lake build
cargo test --manifest-path harness/Cargo.toml --offline --test differential_and_bugs
python scripts/trust_audit.py boundary . --max-unverified-ratio 0.05
python scripts/trust_audit.py self-test . --json
python scripts/trust_audit.py cve-reintro . --spec artifacts/cve_reintro_spec.json --timeout 180
pytest tests/test_libcrux_codecert.py -v
& "$env:USERPROFILE\.gemini\antigravity\bin\agy-verify.exe" publish-audit --repos libcrux-codecert --check-staging-meta --check-ux --paranoid --palomar-ready --pretty
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (Independent Researcher, ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [`jordanendres.com`](https://jordanendres.com))
- **AI Assistance:** Developed with AI assistance from **Gemini 4 Neon xHigh**; all Lean proofs, disproofs, negative controls, Rust tests, and 5-kernel replays were independently machine-verified.
- **Licenses:** Code (`*.lean`, `*.rs`, `*.py`): [`MIT`](LICENSE); Data, witnesses & receipts (`*.json`, `*.toml`): [`CC0-1.0`](LICENSE-DATA-CC0); Documentation & reports (`docs/*.md`): [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0). Upstream `third_party/libcrux` remains under its own `Apache-2.0` license.
- **Non-Affiliation:** Independent research by Jordan D. Endres; not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. These materials are self-published technical reports and open-source artifacts; all third-party product names and trademarks belong to their respective owners.
