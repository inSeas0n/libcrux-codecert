# Security & Responsible Disclosure Policy (`LibcruxCodeCert`)

## 1. Upstream `cryspen/libcrux` Audit Status (`ba253df469d83ff57f7bf2b94a17547fbb49f862`, v0.0.13)

During formal verification of `cryspen/libcrux` (`libcrux-ml-kem` crate `v0.0.13`, pinned read-only at
commit `ba253df469d83ff57f7bf2b94a17547fbb49f862`), **no unpatched live security vulnerability** was
found across the nine formalized security invariants (`S1`–`S9` in
[`LibcruxCodeCert/Spec/SecuritySpec.lean`](LibcruxCodeCert/Spec/SecuritySpec.lean)). All three
historical incremental-API defects modeled in `BugInjection/Historical/` were already remediated
upstream in commits `ed223354be` and `76d020612c`.

We additionally proved a non-exploitable specification-tightness gap: upstream's `hax` `lax`
annotation on `ntt_binomially_sampled_ring_element` (`ntt.rs:29, 322-345`) allows `|re| <= 7` (reaching
`31,175 > 28,296`, above `barrett_reduce`'s documented precondition `28,296`, though still below the
exact `i16` overflow cliff `±31,626`), whereas actual CBD sampling (`eta <= 3`) stays bounded by
`24,771 <= 28,296`.

- **Upstream Security Contacts:** If future extensions of this campaign uncover an unpatched
  vulnerability in `cryspen/libcrux`, report it privately following upstream
  [`SECURITY.md`](https://github.com/cryspen/libcrux/blob/ba253df469d83ff57f7bf2b94a17547fbb49f862/SECURITY.md):
  GitHub Security Advisories at `https://github.com/cryspen/libcrux/security` or private email to
  `security-reports@celabs.eu`.
- **Defensive-Only & Isolated Testing Policy:** All `BugInjection/` witnesses and unified Rust
  patches are strictly mathematical/regression non-vacuity artifacts executed inside disposable
  `TemporaryDirectory()` copies via `rc trust-audit cve-reintro` and `scripts/trust_audit.py`. The
  live read-only upstream checkout under gitignored `third_party/` is never modified in place.

## 2. Reporting Issues in `LibcruxCodeCert`

To report a proof soundness issue, specification gap, or security concern in `LibcruxCodeCert` itself,
contact the author privately at `jdendres93@gmail.com` (Jordan D. Endres, Independent Researcher,
ORCID `0009-0007-1081-324X`).
