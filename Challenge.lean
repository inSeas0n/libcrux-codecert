import LibcruxCodeCert
import BugInjection

/-!
# The Theorems of LibcruxCodeCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar minimal-import
`Challenge.lean` convention (Pure `Init`-only Lean 4.37.0, `0` external libraries):
- Each definitional `example` verifies by `rfl` how the Tier-1 security predicates
  (`LibcruxCodeCert/Spec/SecuritySpec.lean`, `S1`–`S9`) unfold into primitive Lean `Init` types.
- Each theorem `example` restates all **36** curated headline theorems (**23** positive
  soundness, algebraic, bounds, compression, NTT, serialization, constant-time, and
  `pqsievecert-frontier` bridge theorems for `cryspen/libcrux` `libcrux-ml-kem` v0.0.13,
  plus **13** machine-checked `BugInjection/` disproofs covering 3 historical upstream
  defects and 6 realistic single-guard cryptographic/bounds mutants).
- Every `#guard_msgs` block fails `lake build` unless every audited theorem matches
  its exact live axiom footprint strictly within `{propext, Classical.choice, Quot.sound}`
  (`2` zero-axiom, `34` `[propext, Classical.choice, Quot.sound]`; `0` `sorryAx`,
  `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open LibcruxCodeCert.Spec
open LibcruxCodeCert.Proofs

namespace LibcruxCodeCert.Challenge

/-! ## Definitions (Tier-1 `SecuritySpec.lean` Definitional Unfolding Checks, `S1`–`S9`) -/

example (fn : Int → BarrettTrace) :
    BarrettReduceSound fn =
      (∀ v : Int, absLe v BARRETT_INPUT_BOUND →
        let tr := fn v
        fitsI16 tr.qProd ∧ absLe tr.result FIELD_MAX ∧
        tr.result % FIELD_MODULUS = v % FIELD_MODULUS) := rfl

example (fn : Int → Int) :
    MontgomeryReduceSound fn =
      (∀ v : Int, absLe v (FIELD_MAX * MONTGOMERY_R) →
        let r := fn v
        absLe r (FIELD_MAX + HALF_MODULUS_CEIL) ∧
        (absLe v (FIELD_MAX * 32768) → absLe r FIELD_MAX) ∧
        r % FIELD_MODULUS = (v * MONT_R_INV_MOD_Q) % FIELD_MODULUS) := rfl

example (toUns condSub : Int → Int) :
    UnsignedRepSound toUns condSub =
      ((∀ x : Int, absLe x FIELD_MAX →
        0 ≤ toUns x ∧ toUns x ≤ FIELD_MAX ∧ toUns x % FIELD_MODULUS = x % FIELD_MODULUS) ∧
       (∀ x : Int, 0 ≤ x → x < 4096 →
        0 ≤ condSub x ∧ condSub x ≤ FIELD_MAX ∧ condSub x % FIELD_MODULUS = x % FIELD_MODULUS)) := rfl

example (cmpMsg : Nat → Nat) (cmpCt : Nat → Nat → Nat) :
    CompressSound cmpMsg cmpCt =
      ((∀ fe : Nat, fe < FIELD_MODULUS_NAT → cmpMsg fe = fipsCompress 1 fe) ∧
       (∀ d fe : Nat, ValidCiphertextBits d → fe < FIELD_MODULUS_NAT →
        cmpCt d fe = fipsCompress d fe)) := rfl

example (dec1 : Nat → Nat) (decCt : Nat → Nat → Nat) :
    DecompressSound dec1 decCt =
      ((∀ b : Nat, b < 2 → dec1 b = fipsDecompress 1 b ∧ dec1 b < FIELD_MODULUS_NAT) ∧
       (∀ d y : Nat, ValidCiphertextBits d → y < 2 ^ d →
        decCt d y = fipsDecompress d y ∧ decCt d y < FIELD_MODULUS_NAT)) := rfl

example (fwd inv : Int → Int → Int → Int × Int)
    (bmul : Int → Int → Int → Int → Int → Int × Int) :
    NttCoreSound fwd inv bmul =
      ((∀ a b z B : Int, absLe a B → absLe b B → fitsI16 b → absLe z HALF_MODULUS →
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
        c0 % FIELD_MODULUS =
          ((a0 * b0 + a1 * b1 * z * MONT_R_INV_MOD_Q) * MONT_R_INV_MOD_Q) % FIELD_MODULUS ∧
        c1 % FIELD_MODULUS = ((a0 * b1 + a1 * b0) * MONT_R_INV_MOD_Q) % FIELD_MODULUS)) := rfl

example (valPk : Nat → Nat → Nat → Bool) :
    PkModulusCheckSound valPk =
      (∀ b0 b1 b2 : Nat, b0 < 256 → b1 < 256 → b2 < 256 →
        let (c0, c1) := deserialize12Pair b0 b1 b2
        (valPk b0 b1 b2 = true ↔ c0 < FIELD_MODULUS_NAT ∧ c1 < FIELD_MODULUS_NAT)) := rfl

example (sel : List UInt8 → List UInt8 → List UInt8 → List UInt8 → List UInt8) :
    CtFoSelectSound sel =
      (∀ lhsC rhsC lhsS rhsS : List UInt8,
        lhsC.length = rhsC.length → lhsS.length = rhsS.length →
        sel lhsC rhsC lhsS rhsS = if lhsC = rhsC then lhsS else rhsS) := rfl

example (valKp : IncrementalKeyPairInput → Bool) (valSt : List Int → List Int → Bool) :
    IncrementalGuardSound valKp valSt =
      ((∀ kp : IncrementalKeyPairInput,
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
        (∀ x ∈ r, absLe x FIELD_MAX) ∧ (∀ x ∈ e2, absLe x 2))) := rfl

/-! ## Positive Soundness, Bounds & Bridge Theorems (23 Curated Headline Results) -/

example : BarrettReduceSound barrettReduceTrace :=
  LibcruxCodeCert.Proofs.barrett_reduce_sound

example :
    fitsI16 (barrettReduceTrace 31625).qProd ∧
    ¬ fitsI16 (barrettReduceTrace 31626).qProd ∧
    fitsI16 (barrettReduceTrace (-31625)).qProd ∧
    ¬ fitsI16 (barrettReduceTrace (-31626)).qProd :=
  LibcruxCodeCert.Proofs.barrett_overflow_cliff_at_31626

example : ∀ (v : Int), absLe v (FIELD_MAX * MONTGOMERY_R) →
    let tr := montgomeryReduceTrace v
    MONTGOMERY_R * tr.result = v - tr.kLowI16 * FIELD_MODULUS ∧
    fitsI16 tr.kLowI16 ∧ fitsI32 tr.kTimesMod :=
  @LibcruxCodeCert.Proofs.montgomery_exact_identity

example : MontgomeryReduceSound montgomeryReduceElement :=
  LibcruxCodeCert.Proofs.montgomery_reduce_sound

example : ∀ (fe fer : Int), fitsI16 fe → absLe fer HALF_MODULUS →
    let r := montgomeryMultiplyFeByFer fe fer
    fitsI32 (fe * fer) ∧ absLe r FIELD_MAX ∧
    r % FIELD_MODULUS = (fe * fer * MONT_R_INV_MOD_Q) % FIELD_MODULUS :=
  @LibcruxCodeCert.Proofs.montgomery_multiply_fe_by_fer_sound

example : UnsignedRepSound toUnsignedRepresentativeElem condSubtract3329Elem :=
  LibcruxCodeCert.Proofs.unsigned_rep_and_cond_sub_sound

example : ∀ (x : Int), fitsI16 x →
    absLe (toStandardDomainElem x) FIELD_MAX ∧
    (toStandardDomainElem x) % FIELD_MODULUS = (x * MONTGOMERY_R) % FIELD_MODULUS ∧
    (128 * INV_NTT_MONT_FACTOR * MONT_R_INV_MOD_Q) % FIELD_MODULUS =
      MONTGOMERY_R % FIELD_MODULUS :=
  @LibcruxCodeCert.Proofs.montgomery_domain_constants_sound

example : ∀ (fe : Nat), fe < FIELD_MODULUS_NAT →
    compressMessageCoefficient fe = (if 833 ≤ fe ∧ fe ≤ 2496 then 1 else 0) ∧
    compressMessageCoefficient fe = fipsCompress 1 fe :=
  @LibcruxCodeCert.Proofs.compress_message_coefficient_exact

example : CompressSound compressMessageCoefficient compressCiphertextCoefficient :=
  LibcruxCodeCert.Proofs.compress_sound

example : DecompressSound decompress1Elem decompressCiphertextCoefficientElem :=
  LibcruxCodeCert.Proofs.decompress_sound

example :
    (∀ b : Nat, b < 2 → compressMessageCoefficient (decompress1Elem b) = b) ∧
    (∀ d x : Nat, (d = 1 ∨ ValidCiphertextBits d) → x < FIELD_MODULUS_NAT →
      modDistQ (fipsDecompress d (fipsCompress d x)) x ≤ fipsCompressionErrorBound d) ∧
    (∀ d y : Nat, ValidCiphertextBits d → y < 2 ^ d →
      fitsI32 ((2 * y * FIELD_MODULUS_NAT + 2 ^ d : Nat) : Int)) :=
  LibcruxCodeCert.Proofs.compress_decompress_roundtrip_and_distortion

example :
    fipsCompressionErrorBound 10 = 2 ∧
    fipsCompressionErrorBound 11 = 1 ∧
    fipsCompressionErrorBound 4 = 105 ∧
    fipsCompressionErrorBound 5 = 53 ∧
    (∀ x : Nat, x < FIELD_MODULUS_NAT →
      modDistQ (fipsDecompress 4 (fipsCompress 4 x)) x +
      modDistQ (fipsDecompress 10 (fipsCompress 10 x)) x < 832) :=
  LibcruxCodeCert.Proofs.pqsieve_mlkem_lwe_norm_bridge

example :
    ZETAS_TIMES_MONTGOMERY_R.length = 128 ∧
    (List.range 128).all (fun i =>
      match ZETAS_TIMES_MONTGOMERY_R[i]? with
      | some z => (z == expectedZetaMont i) && (-1664 ≤ z) && (z ≤ 1664)
      | none => false) = true :=
  LibcruxCodeCert.Proofs.zetas_table_exact_and_bounded

example : ∀ (a b z : Int),
    absLe a (4 * FIELD_MAX) → absLe b (4 * FIELD_MAX) → absLe z HALF_MODULUS →
    let (o0, o1) := invNttButterfly a b z
    fitsI16 (b + a) ∧ fitsI16 (b - a) ∧
    absLe (b + a) BARRETT_INPUT_BOUND ∧
    absLe o0 FIELD_MAX ∧ absLe o1 FIELD_MAX ∧
    o0 % FIELD_MODULUS = (b + a) % FIELD_MODULUS ∧
    o1 % FIELD_MODULUS = ((b - a) * z * MONT_R_INV_MOD_Q) % FIELD_MODULUS :=
  @LibcruxCodeCert.Proofs.inv_ntt_butterfly_sound

example : ∀ (a0 a1 b0 b1 z : Int),
    absLe a0 FIELD_MAX → absLe a1 FIELD_MAX →
    absLe b0 FIELD_MAX → absLe b1 FIELD_MAX → absLe z HALF_MODULUS →
    let tr := nttMultiplyBinomialsTrace a0 a1 b0 b1 z
    fitsI32 tr.a0b0 ∧ fitsI32 tr.a1b1 ∧ fitsI32 tr.a1b1Zeta ∧
    fitsI32 tr.sum0 ∧ fitsI32 tr.a0b1 ∧ fitsI32 tr.a1b0 ∧ fitsI32 tr.sum1 ∧
    absLe tr.c0 FIELD_MAX ∧ absLe tr.c1 FIELD_MAX ∧
    tr.c0 % FIELD_MODULUS =
      ((a0 * b0 + a1 * b1 * z * MONT_R_INV_MOD_Q) * MONT_R_INV_MOD_Q) % FIELD_MODULUS ∧
    tr.c1 % FIELD_MODULUS =
      ((a0 * b1 + a1 * b0) * MONT_R_INV_MOD_Q) % FIELD_MODULUS :=
  @LibcruxCodeCert.Proofs.ntt_multiply_binomials_sound

example :
    forwardNttBound FIELD_MAX 7 = 26624 ∧
    forwardNttBound FIELD_MAX 7 ≤ BARRETT_INPUT_BOUND ∧
    (∀ a b : Int, absLe a 3 → absLe b 3 →
      let (a', b') := nttLayer7Unreduced a b
      absLe a' 4803 ∧ absLe b' 4803 ∧
      a' % FIELD_MODULUS = (a + b * (-1600)) % FIELD_MODULUS ∧
      b' % FIELD_MODULUS = (a - b * (-1600)) % FIELD_MODULUS) ∧
    forwardNttBound 4803 6 = 24771 ∧
    forwardNttBound 4803 6 ≤ BARRETT_INPUT_BOUND ∧
    forwardNttBound 11207 6 = 31175 ∧
    BARRETT_INPUT_BOUND < forwardNttBound 11207 6 ∧
    forwardNttBound 11207 6 ≤ 31625 ∧
    (∀ k : Nat, (k = 2 ∨ k = 3 ∨ k = 4) → invNttInputBound k ≤ 4 * FIELD_MAX) :=
  LibcruxCodeCert.Proofs.ntt_7layer_bounds_sound

example : NttCoreSound nttButterfly invNttButterfly nttMultiplyBinomials :=
  LibcruxCodeCert.Proofs.ntt_core_sound

example :
    (∀ v0 v1 : Nat, v0 < 4096 → v1 < 4096 →
      let (b0, b1, b2) := serialize12Pair v0 v1
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ deserialize12Pair b0 b1 b2 = (v0, v1)) ∧
    (∀ b0 b1 b2 : Nat, b0 < 256 → b1 < 256 → b2 < 256 →
      let (v0, v1) := deserialize12Pair b0 b1 b2
      v0 < 4096 ∧ v1 < 4096 ∧ serialize12Pair v0 v1 = (b0, b1, b2)) :=
  LibcruxCodeCert.Proofs.serialize12_deserialize12_bijection

example :
    PkModulusCheckSound validatePkTriple ∧
    (∀ b0 b1 b2 : Nat, b0 < 256 → b1 < 256 → b2 < 256 →
      validatePkTriple b0 b1 b2 = coefficientsBelowQTriple b0 b1 b2) :=
  LibcruxCodeCert.Proofs.validate_pk_modulus_check_sound

example : ∀ (b0 b1 b2 : Nat) (acc : List Nat),
    acc.length ≤ 16 → (∀ x ∈ acc, x < FIELD_MODULUS_NAT) →
    let out := rejSampleTriple b0 b1 b2 acc
    out.length ≤ 16 ∧ (∀ x ∈ out, x < FIELD_MODULUS_NAT) :=
  @LibcruxCodeCert.Proofs.rej_sample_triple_sound

example : ∀ (v : UInt8), ctInzU8 v = if v = 0 then 0 else 1 :=
  @LibcruxCodeCert.Proofs.ct_inz_sound

example : CtFoSelectSound ctCompareSelect :=
  LibcruxCodeCert.Proofs.ct_compare_select_sound

example : IncrementalGuardSound validateIncrementalKeyPair validateEncapsState :=
  LibcruxCodeCert.Proofs.incremental_guard_sound

/-! ## BugInjection Disproofs (13 Curated Refutation Results: 3 Historical + 8 Mutant + 2 Combined) -/

example : ¬ IncrementalGuardSound BugInjection.Historical.IncrementalPk2NonCanonical.mutantValidateKp validateEncapsState :=
  BugInjection.Historical.IncrementalPk2NonCanonical.disproof

example : ¬ IncrementalGuardSound validateIncrementalKeyPair BugInjection.Historical.IncrementalStateOutOfRange.mutantValidateState :=
  BugInjection.Historical.IncrementalStateOutOfRange.disproof

example : ¬ IncrementalGuardSound BugInjection.Historical.IncrementalUncheckedPkHash.mutantValidateKp validateEncapsState :=
  BugInjection.Historical.IncrementalUncheckedPkHash.disproof

example : ¬ BarrettReduceSound BugInjection.Mutants.BarrettRoundingBiasDrop.barrettMutantTrace :=
  BugInjection.Mutants.BarrettRoundingBiasDrop.disproof

example : ¬ MontgomeryReduceSound BugInjection.Mutants.MontgomeryNegatedQInv.montgomeryMutantElement :=
  BugInjection.Mutants.MontgomeryNegatedQInv.disproof

example : ¬ NttCoreSound BugInjection.Mutants.MontgomeryNegatedQInv.nttButterflyMutant invNttButterfly nttMultiplyBinomials :=
  BugInjection.Mutants.MontgomeryNegatedQInv.disproof_ntt

example : ¬ CompressSound compressMessageCoefficient BugInjection.Mutants.CompressRoundingOffByOne.compressCtMutant :=
  BugInjection.Mutants.CompressRoundingOffByOne.disproof

example : ¬ DecompressSound decompress1Elem BugInjection.Mutants.DecompressDropHalfRounding.decompressCtMutant :=
  BugInjection.Mutants.DecompressDropHalfRounding.disproof

example : ¬ CtFoSelectSound BugInjection.Mutants.CtSelectInvertedMask.ctCompareSelectMutant :=
  BugInjection.Mutants.CtSelectInvertedMask.disproof

example : ¬ PkModulusCheckSound BugInjection.Mutants.ValidatePkSkipCondSub.validatePkMutant :=
  BugInjection.Mutants.ValidatePkSkipCondSub.disproof

example : ¬ UnsignedRepSound toUnsignedRepresentativeElem BugInjection.Mutants.ValidatePkSkipCondSub.condSubIdentity :=
  BugInjection.Mutants.ValidatePkSkipCondSub.disproof_cond_sub

example :
    ¬ IncrementalGuardSound BugInjection.Historical.IncrementalPk2NonCanonical.mutantValidateKp validateEncapsState ∧
    ¬ IncrementalGuardSound validateIncrementalKeyPair BugInjection.Historical.IncrementalStateOutOfRange.mutantValidateState ∧
    ¬ IncrementalGuardSound BugInjection.Historical.IncrementalUncheckedPkHash.mutantValidateKp validateEncapsState :=
  BugInjection.Proofs.all_historical_disproofs

example :
    ¬ BarrettReduceSound BugInjection.Mutants.BarrettRoundingBiasDrop.barrettMutantTrace ∧
    ¬ MontgomeryReduceSound BugInjection.Mutants.MontgomeryNegatedQInv.montgomeryMutantElement ∧
    ¬ NttCoreSound BugInjection.Mutants.MontgomeryNegatedQInv.nttButterflyMutant invNttButterfly nttMultiplyBinomials ∧
    ¬ CompressSound compressMessageCoefficient BugInjection.Mutants.CompressRoundingOffByOne.compressCtMutant ∧
    ¬ DecompressSound decompress1Elem BugInjection.Mutants.DecompressDropHalfRounding.decompressCtMutant ∧
    ¬ CtFoSelectSound BugInjection.Mutants.CtSelectInvertedMask.ctCompareSelectMutant ∧
    ¬ PkModulusCheckSound BugInjection.Mutants.ValidatePkSkipCondSub.validatePkMutant ∧
    ¬ UnsignedRepSound toUnsignedRepresentativeElem BugInjection.Mutants.ValidatePkSkipCondSub.condSubIdentity :=
  BugInjection.Proofs.all_mutant_disproofs

/-! ## Axiom Footprint Pins (`#guard_msgs`) -/

/-- info: 'LibcruxCodeCert.Proofs.barrett_reduce_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.barrett_reduce_sound

/-- info: 'LibcruxCodeCert.Proofs.barrett_overflow_cliff_at_31626' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.barrett_overflow_cliff_at_31626

/-- info: 'LibcruxCodeCert.Proofs.montgomery_exact_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.montgomery_exact_identity

/-- info: 'LibcruxCodeCert.Proofs.montgomery_reduce_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.montgomery_reduce_sound

/-- info: 'LibcruxCodeCert.Proofs.montgomery_multiply_fe_by_fer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.montgomery_multiply_fe_by_fer_sound

/-- info: 'LibcruxCodeCert.Proofs.unsigned_rep_and_cond_sub_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.unsigned_rep_and_cond_sub_sound

/-- info: 'LibcruxCodeCert.Proofs.montgomery_domain_constants_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.montgomery_domain_constants_sound

/-- info: 'LibcruxCodeCert.Proofs.compress_message_coefficient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.compress_message_coefficient_exact

/-- info: 'LibcruxCodeCert.Proofs.compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.compress_sound

/-- info: 'LibcruxCodeCert.Proofs.decompress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.decompress_sound

/-- info: 'LibcruxCodeCert.Proofs.compress_decompress_roundtrip_and_distortion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.compress_decompress_roundtrip_and_distortion

/-- info: 'LibcruxCodeCert.Proofs.pqsieve_mlkem_lwe_norm_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.pqsieve_mlkem_lwe_norm_bridge

/-- info: 'LibcruxCodeCert.Proofs.zetas_table_exact_and_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.zetas_table_exact_and_bounded

/-- info: 'LibcruxCodeCert.Proofs.inv_ntt_butterfly_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.inv_ntt_butterfly_sound

/-- info: 'LibcruxCodeCert.Proofs.ntt_multiply_binomials_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.ntt_multiply_binomials_sound

/-- info: 'LibcruxCodeCert.Proofs.ntt_7layer_bounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.ntt_7layer_bounds_sound

/-- info: 'LibcruxCodeCert.Proofs.ntt_core_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.ntt_core_sound

/-- info: 'LibcruxCodeCert.Proofs.serialize12_deserialize12_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.serialize12_deserialize12_bijection

/-- info: 'LibcruxCodeCert.Proofs.validate_pk_modulus_check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.validate_pk_modulus_check_sound

/-- info: 'LibcruxCodeCert.Proofs.rej_sample_triple_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.rej_sample_triple_sound

/-- info: 'LibcruxCodeCert.Proofs.ct_inz_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.ct_inz_sound

/-- info: 'LibcruxCodeCert.Proofs.ct_compare_select_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.ct_compare_select_sound

/-- info: 'LibcruxCodeCert.Proofs.incremental_guard_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LibcruxCodeCert.Proofs.incremental_guard_sound

/-- info: 'BugInjection.Historical.IncrementalPk2NonCanonical.disproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Historical.IncrementalPk2NonCanonical.disproof

/-- info: 'BugInjection.Historical.IncrementalStateOutOfRange.disproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Historical.IncrementalStateOutOfRange.disproof

/-- info: 'BugInjection.Historical.IncrementalUncheckedPkHash.disproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Historical.IncrementalUncheckedPkHash.disproof

/-- info: 'BugInjection.Mutants.BarrettRoundingBiasDrop.disproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.BarrettRoundingBiasDrop.disproof

/-- info: 'BugInjection.Mutants.MontgomeryNegatedQInv.disproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.MontgomeryNegatedQInv.disproof

/-- info: 'BugInjection.Mutants.MontgomeryNegatedQInv.disproof_ntt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.MontgomeryNegatedQInv.disproof_ntt

/-- info: 'BugInjection.Mutants.CompressRoundingOffByOne.disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.CompressRoundingOffByOne.disproof

/-- info: 'BugInjection.Mutants.DecompressDropHalfRounding.disproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.DecompressDropHalfRounding.disproof

/-- info: 'BugInjection.Mutants.CtSelectInvertedMask.disproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.CtSelectInvertedMask.disproof

/-- info: 'BugInjection.Mutants.ValidatePkSkipCondSub.disproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.ValidatePkSkipCondSub.disproof

/-- info: 'BugInjection.Mutants.ValidatePkSkipCondSub.disproof_cond_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.ValidatePkSkipCondSub.disproof_cond_sub

/-- info: 'BugInjection.Proofs.all_historical_disproofs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Proofs.all_historical_disproofs

/-- info: 'BugInjection.Proofs.all_mutant_disproofs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Proofs.all_mutant_disproofs

end LibcruxCodeCert.Challenge
