# Agent Workspace Guidelines (`libcrux-codecert`)

- **Read-Only `third_party/`:** Never edit `third_party/libcrux` in place. All Rust patch and CVE-reintroduction tests run strictly inside disposable `TemporaryDirectory()` copies via `rc trust-audit cve-reintro` and `scripts/trust_audit.py cve-reintro`.
- **Zero-GPU & Offline Determinism:** Keep `CUDA_VISIBLE_DEVICES=-1`, `HIPPO_TELEMETRY=0`, `ELAN_NO_UPDATE=1`, `PYTHONUTF8=1`. The Rust harness (`harness/`) is `#![forbid(unsafe_code)]` with a committed `Cargo.lock` so offline isolated runs work deterministically.
- **No Unsanctioned Push or Release:** Keep this workspace strictly local until explicit human approval for any remote push or archival minting.
- **Pure-`Init` Lean 4.37.0 Hygiene:** Maintain `0 sorry`, `0 native_decide`, `0 bv_decide`, `0 grind`, `0` custom axioms, and `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]`. Always invoke Lake from the repository root (`lake build`, never `lake -d`).
- **Verification Gates:** After any edit, run `lake build`, `python scripts/trust_audit.py boundary .`, `python scripts/trust_audit.py self-test . --json`, `python scripts/trust_audit.py cve-reintro . --spec artifacts/cve_reintro_spec.json`, `pytest tests/ -v`, and `agy-verify publish-audit --repos libcrux-codecert --check-staging-meta --check-ux --paranoid --palomar-ready --pretty`.
