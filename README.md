<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="LibcruxCodeCert v1.0.0: Real-Code Formal Verification and BugInjection Suite for cryspen/libcrux ML-KEM" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`pqsievecert-frontier`](https://github.com/inSeas0n/pqsievecert-frontier) · [`rbpf-codecert`](https://jordanendres.com/systems) · [Agent Index](llms.txt) · [Security Policy](SECURITY.md)
<!-- fleet:constellation:end -->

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

| Gate | Measured Result | Verification Command / Artifact |
|---|---|---|
| **Lean 4.37.0 Positive + Disproof Build** | **97 / 97** Lake jobs (`45` positive `.lean` modules, `60` theorems total = `38` in `LibcruxCodeCert/` + `22` in `BugInjection/`, `0` errors, `0` warnings, `0 sorry`) | `lake build` |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **36 / 36** curated theorems, axioms `<= {propext, Classical.choice, Quot.sound}` (`2` zero-axiom, `34` standard) | [`comparator.json`](comparator.json) · [`Challenge.lean`](Challenge.lean) |
| **Machine-Checked `BugInjection/` Disproofs** | **9 / 9 vulnerabilities** (**13** `0 sorry` disproof theorems): **3** Historical incremental reverts (`ed223354be`/`76d020612c`) + **6** cryptographic/bounds Mutants (`M1`–`M6`) | [`BugInjection/README.md`](BugInjection/README.md) |
| **Isolated Rust CVE-Reintroduction Gate** | **9 / 9 `PASS_BUG_CAUGHT`** in disposable `TemporaryDirectory()` via both `rc trust-audit cve-reintro` and `scripts/trust_audit.py` (`live_repo_unchanged = true`) | [`artifacts/cve_reintro_report.json`](artifacts/cve_reintro_report.json) |
| **Zero-Unsafe Rust Differential Harness** | **11 / 11 tests pass** (`#![forbid(unsafe_code)]`, ML-KEM-512/768/1024 + incremental + NTT-domain `Decompress_10` annihilator + intrinsic `sk < 3329` canonicality) | [`harness/tests/differential_and_bugs.rs`](harness/tests/differential_and_bugs.rs) |
| **Tier-1 Human-Audit Trust Boundary** | **`3.4172%`** (`72 / 2,107` code LOC `<= 5.00%`: `72` LOC `SecuritySpec.lean`, `0` Rust `unsafe`, `0` forbidden Lean; `2,588 B <= 8 KiB` review packet; combined Tier-1 + `260` LOC Tier-2 manual model = `15.76%`) | [`artifacts/human_review_packet.md`](artifacts/human_review_packet.md) |
| **Failing Negative Controls & Conference Notebook** | **5 / 5** `neg/` controls fail Lean elaboration (`rc = 1`); **37** verified entries deposited (`2 / 2` unverified controls rejected with `REJECT_UNVERIFIED_CLAIM`; `3,515 B` scoped / `6,061 B` raw digest) | [`neg/`](neg/) · [`artifacts/conference_deposit_summary.json`](artifacts/conference_deposit_summary.json) |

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
