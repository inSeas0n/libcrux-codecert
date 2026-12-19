# Human-Audit Trust Boundary Review Packet (`libcrux-codecert`)

- **Verdict:** `PASS_TRUST_BOUNDARY`
- **Tier-1 Baumol Review Fraction (`beta_audit`):** `3.4172%` (`72` / `2107` code LOC; threshold `<= 5.00%`)
- **Disjoint Machine-Verified Lean Proof Surface (`Proofs/`, `Theorems.lean`, `Challenge.lean`, `BugInjection/`, `LibcruxCodeCert.lean`; `0 sorry`, `0 axiom`, `0 native_decide`):** `1407` code LOC
- **Safe Rust Harness Surface (`#![forbid(unsafe_code)]`):** `368` code LOC
- **Tier-1 Human-Audited Security Spec (`SecuritySpec.lean`):** `72` code LOC
- **Audited Rust `unsafe` Lines:** `0` code LOC
- **Forbidden Lean Primitives (`sorry`/`axiom`/`native_decide`/`implemented_by`):** `0` code LOC
- **C FFI Shim Lines:** `0` code LOC
- **Tier-2 Manual Rust-to-Lean Model Surface (`LibcruxCodeCert/Spec/{Constants,Arithmetic,Compress,Ntt,SerializeAndCt}.lean`):** `260` code LOC (Combined Tier-1 + Tier-2: `332` / `2107` = `15.76%`; disjoint sum `72 + 260 + 1407 + 368 = 2107` LOC)

## Prioritized Human Review Checklist

| Priority | Location | Category | Declaration / Code |
|---|---|---|---|
| `AUDIT_TIER1` | `LibcruxCodeCert/Spec/SecuritySpec.lean:24` | `tier1_security_spec` | `def BarrettReduceSound (fn : Int → BarrettTrace) : Prop :=` |
| `AUDIT_TIER1` | `LibcruxCodeCert/Spec/SecuritySpec.lean:31` | `tier1_security_spec` | `def MontgomeryReduceSound (fn : Int → Int) : Prop :=` |
| `AUDIT_TIER1` | `LibcruxCodeCert/Spec/SecuritySpec.lean:40` | `tier1_security_spec` | `def UnsignedRepSound (toUns condSub : Int → Int) : Prop :=` |
| `AUDIT_TIER1` | `LibcruxCodeCert/Spec/SecuritySpec.lean:48` | `tier1_security_spec` | `def CompressSound (cmpMsg : Nat → Nat) (cmpCt : Nat → Nat → Nat) : Prop :=` |
| `AUDIT_TIER1` | `LibcruxCodeCert/Spec/SecuritySpec.lean:55` | `tier1_security_spec` | `def DecompressSound (dec1 : Nat → Nat) (decCt : Nat → Nat → Nat) : Prop :=` |
| `AUDIT_TIER1` | `LibcruxCodeCert/Spec/SecuritySpec.lean:63` | `tier1_security_spec` | `def NttCoreSound (fwd inv : Int → Int → Int → Int × Int)` |
| `AUDIT_TIER1` | `LibcruxCodeCert/Spec/SecuritySpec.lean:84` | `tier1_security_spec` | `def PkModulusCheckSound (valPk : Nat → Nat → Nat → Bool) : Prop :=` |
| `AUDIT_TIER1` | `LibcruxCodeCert/Spec/SecuritySpec.lean:91` | `tier1_security_spec` | `def CtFoSelectSound (sel : List UInt8 → List UInt8 → List UInt8 → List UInt8 → List UInt8) : Prop :=` |
| `AUDIT_TIER1` | `LibcruxCodeCert/Spec/SecuritySpec.lean:100` | `tier1_security_spec` | `def IncrementalGuardSound (valKp : IncrementalKeyPairInput → Bool)` |
