# `BugInjection/` Non-Vacuity & Vulnerability Disproof Suite (`libcrux-codecert`)

Modeled on `google-deepmind/code-verification` (`BugInjection/`) and `rbpf-codecert`.
Contains **9** concrete ML-KEM vulnerabilities (**3** real historical defects from
`cryspen/libcrux` commits `ed223354be` and `76d020612c`, plus **6** single-guard
cryptographic/bounds mutants) refuting **every** Tier-1 security predicate `S1`–`S9`
with `0 sorry` in Pure-`Init` Lean 4.37.0, paired with `git apply --check`-verified
unified Rust patches tested inside a disposable `TemporaryDirectory()`.

- [Historical (`3` bugs)](Historical/README.md) — [`Historical/bugs.toml`](Historical/bugs.toml)
- [Mutants (`6` bugs)](Mutants/README.md) — [`Mutants/bugs.toml`](Mutants/bugs.toml)
- [Pipeline Documentation](PIPELINE.md)
