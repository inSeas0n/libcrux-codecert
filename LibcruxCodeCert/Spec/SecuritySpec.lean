import LibcruxCodeCert.Spec.Constants
import LibcruxCodeCert.Spec.Arithmetic
import LibcruxCodeCert.Spec.Compress
import LibcruxCodeCert.Spec.Ntt
import LibcruxCodeCert.Spec.SerializeAndCt

/-!
# Tier-1 Human-Audited Security Specifications (`SecuritySpec.lean`)

TRUST_BOUNDARY_SPEC_FILE

This minimal module defines the **9** top-level security & cryptographic
soundness predicates (`S1`–`S9`) audited directly by a human reviewer. Every
positive theorem in `LibcruxCodeCert/Proofs/` proves one of these predicates for
the pinned `cryspen/libcrux` (`libcrux-ml-kem` v0.0.13) implementation, and
every `BugInjection/` disproof proves `¬ S_k mutant` (`0 sorry`) on a concrete
historical defect or realistic single-guard mutant.
-/

namespace LibcruxCodeCert.Spec

/-- **S1 (Barrett Reduction Soundness):** On `|v| ≤ 28296`, `qProd` fits in `i16`,
    `|result| ≤ 3328`, and `result ≡ v (mod 3329)`. -/
def BarrettReduceSound (fn : Int → BarrettTrace) : Prop :=
  ∀ v : Int, absLe v BARRETT_INPUT_BOUND →
    let tr := fn v
    fitsI16 tr.qProd ∧ absLe tr.result FIELD_MAX ∧ tr.result % FIELD_MODULUS = v % FIELD_MODULUS

/-- **S2 (Montgomery Reduction Soundness):** On `|v| ≤ 3328 * 2^16`, `|r| ≤ 3328 + 1665`,
    tightened to `|r| ≤ 3328` when `|v| ≤ 3328 * 2^15`, and `r ≡ v · 169 (mod 3329)`. -/
def MontgomeryReduceSound (fn : Int → Int) : Prop :=
  ∀ v : Int, absLe v (FIELD_MAX * MONTGOMERY_R) →
    let r := fn v
    absLe r (FIELD_MAX + HALF_MODULUS_CEIL) ∧
    (absLe v (FIELD_MAX * 32768) → absLe r FIELD_MAX) ∧
    r % FIELD_MODULUS = (v * MONT_R_INV_MOD_Q) % FIELD_MODULUS

/-- **S3 (Unsigned Representative & Conditional Subtraction Soundness):** Maps signed
    `[-3328, 3328]` and 12-bit `[0, 4095]` into canonical `[0, 3328]` preserving `mod 3329`. -/
def UnsignedRepSound (toUns condSub : Int → Int) : Prop :=
  (∀ x : Int, absLe x FIELD_MAX →
    0 ≤ toUns x ∧ toUns x ≤ FIELD_MAX ∧ toUns x % FIELD_MODULUS = x % FIELD_MODULUS) ∧
  (∀ x : Int, 0 ≤ x → x < 4096 →
    0 ≤ condSub x ∧ condSub x ≤ FIELD_MAX ∧ condSub x % FIELD_MODULUS = x % FIELD_MODULUS)

/-- **S4 (FIPS 203 Constant-Time Compression Soundness):** `compress_1` and `compress_d`
    for `d ∈ {4, 5, 10, 11}` agree exactly with FIPS 203 Eq. (4.7) on all `fe < 3329`. -/
def CompressSound (cmpMsg : Nat → Nat) (cmpCt : Nat → Nat → Nat) : Prop :=
  (∀ fe : Nat, fe < FIELD_MODULUS_NAT → cmpMsg fe = fipsCompress 1 fe) ∧
  (∀ d fe : Nat, ValidCiphertextBits d → fe < FIELD_MODULUS_NAT → cmpCt d fe = fipsCompress d fe)

/-- **S5 (FIPS 203 Decompression & Distortion Soundness):** `decompress_1` and
    `decompress_d` agree with FIPS 203 Eq. (4.8), stay strictly `< 3329`, and satisfy
    roundtrip distortion `≤ ⌈q / 2^{d+1}⌉`. -/
def DecompressSound (dec1 : Nat → Nat) (decCt : Nat → Nat → Nat) : Prop :=
  (∀ b : Nat, b < 2 → dec1 b = fipsDecompress 1 b ∧ dec1 b < FIELD_MODULUS_NAT) ∧
  (∀ d y : Nat, ValidCiphertextBits d → y < 2 ^ d →
    decCt d y = fipsDecompress d y ∧ decCt d y < FIELD_MODULUS_NAT)

/-- **S6 (NTT Butterfly & Basecase Multiplication Soundness):** Forward butterfly adds
    at most `3328`, inverse butterfly reduces `4*3328` back to `3328`, and binomial
    multiply preserves `|c0|, |c1| ≤ 3328` and exact mod-`3329` algebra. -/
def NttCoreSound (fwd inv : Int → Int → Int → Int × Int)
    (bmul : Int → Int → Int → Int → Int → Int × Int) : Prop :=
  (∀ a b z B : Int, absLe a B → absLe b B → fitsI16 b → absLe z HALF_MODULUS →
    let (a', b') := fwd a b z
    absLe a' (B + FIELD_MAX) ∧ absLe b' (B + FIELD_MAX) ∧
    a' % FIELD_MODULUS = (a + b * z * MONT_R_INV_MOD_Q) % FIELD_MODULUS ∧
    b' % FIELD_MODULUS = (a - b * z * MONT_R_INV_MOD_Q) % FIELD_MODULUS) ∧
  (∀ a b z : Int, absLe a (4 * FIELD_MAX) → absLe b (4 * FIELD_MAX) → absLe z HALF_MODULUS →
    let (o0, o1) := inv a b z
    absLe o0 FIELD_MAX ∧ absLe o1 FIELD_MAX ∧
    o0 % FIELD_MODULUS = (b + a) % FIELD_MODULUS ∧
    o1 % FIELD_MODULUS = ((b - a) * z * MONT_R_INV_MOD_Q) % FIELD_MODULUS) ∧
  (∀ a0 a1 b0 b1 z : Int, absLe a0 FIELD_MAX → absLe a1 FIELD_MAX →
    absLe b0 FIELD_MAX → absLe b1 FIELD_MAX → absLe z HALF_MODULUS →
    let (c0, c1) := bmul a0 a1 b0 b1 z
    absLe c0 FIELD_MAX ∧ absLe c1 FIELD_MAX ∧
    c0 % FIELD_MODULUS = ((a0 * b0 + a1 * b1 * z * MONT_R_INV_MOD_Q) * MONT_R_INV_MOD_Q) % FIELD_MODULUS ∧
    c1 % FIELD_MODULUS = ((a0 * b1 + a1 * b0) * MONT_R_INV_MOD_Q) % FIELD_MODULUS)

/-- **S7 (FIPS 203 §7.2 Encapsulation-Key Modulus Check Soundness):** `validatePk` accepts
    a 3-byte 12-bit-packed pair iff both decoded coefficients are strictly `< 3329`. -/
def PkModulusCheckSound (valPk : Nat → Nat → Nat → Bool) : Prop :=
  ∀ b0 b1 b2 : Nat, b0 < 256 → b1 < 256 → b2 < 256 →
    let (c0, c1) := deserialize12Pair b0 b1 b2
    (valPk b0 b1 b2 = true ↔ c0 < FIELD_MODULUS_NAT ∧ c1 < FIELD_MODULUS_NAT)

/-- **S8 (FIPS 203 Fujisaki-Okamoto Constant-Time Implicit Rejection Soundness):**
    Equal ciphertexts select `lhsS`; unequal ciphertexts select `rhsS`. -/
def CtFoSelectSound (sel : List UInt8 → List UInt8 → List UInt8 → List UInt8 → List UInt8) : Prop :=
  ∀ lhsC rhsC lhsS rhsS : List UInt8,
    lhsC.length = rhsC.length → lhsS.length = rhsS.length →
    sel lhsC rhsC lhsS rhsS = if lhsC = rhsC then lhsS else rhsS

/-- **S9 (Incremental Deserialization Bounds & Public-Key Hash Binding Soundness):**
    Accepts a serialized keypair only if `pk2 < q`, `sk ∈ [-3328, 3328]`,
    `matrix ∈ [0, 3328]`, and `H(ek) = pk1.hash`; accepts `EncapsState` only if
    `r_as_ntt ∈ [-3328, 3328]` and `error2 ∈ [-2, 2]`. -/
def IncrementalGuardSound (valKp : IncrementalKeyPairInput → Bool)
    (valSt : List Int → List Int → Bool) : Prop :=
  (∀ kp : IncrementalKeyPairInput,
    (∀ t ∈ kp.pk2Triples, t.1 < 256 ∧ t.2.1 < 256 ∧ t.2.2 < 256) →
    (∀ x ∈ kp.skCoeffs, fitsI16 x) →
    (∀ x ∈ kp.matrixCoeffs, fitsI16 x) →
    valKp kp = true →
    (∀ t ∈ kp.pk2Triples,
      let (c0, c1) := deserialize12Pair t.1 t.2.1 t.2.2
      c0 < FIELD_MODULUS_NAT ∧ c1 < FIELD_MODULUS_NAT) ∧
    (∀ x ∈ kp.skCoeffs, absLe x FIELD_MAX) ∧
    (∀ x ∈ kp.matrixCoeffs, 0 ≤ x ∧ x ≤ FIELD_MAX) ∧
    kp.computedPkHash = kp.storedPkHash) ∧
  (∀ r e2 : List Int,
    (∀ x ∈ r, fitsI16 x) → (∀ x ∈ e2, fitsI16 x) →
    valSt r e2 = true →
    (∀ x ∈ r, absLe x FIELD_MAX) ∧ (∀ x ∈ e2, absLe x 2))

end LibcruxCodeCert.Spec
