# Bug-Injection & Isolated CVE-Reintroduction Pipeline

1. **Static Lean Disproofs (`lake build BugInjection`):** Compiles all `9`
   `Witness.lean` / `NonVacuity.lean` / `Disproof.lean` modules (`11` individual
   disproof theorems + `2` combined suites) under `-DwarningAsError=true -Dwarn.sorry=true`.
2. **Isolated Rust CVE-Reintroduction (`rc trust-audit cve-reintro` & `scripts/trust_audit.py cve-reintro`):**
   Copies `third_party/libcrux` and `harness/` into a disposable `TemporaryDirectory()`,
   verifies each `.diff` SHA-256, applies the patch inside the temp copy only, runs the
   targeted `cargo test` gate, and asserts non-zero exit + expected `WITNESS_*` token
   (`PASS_BUG_CAUGHT`, failing closed with `FAIL_SILENT_PASS_MIRAGE` on `rc == 0`).
3. **Zero Live-Repo Drift:** Pre/post SHA-256 and mtime fingerprints verify
   `third_party/libcrux` remains byte-identical (`live_repo_unchanged: true`).
