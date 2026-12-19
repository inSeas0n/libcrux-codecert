import LibcruxCodeCert.Spec.SecuritySpec

/-!
# Soundness Proofs for ML-KEM Field & Modular Reductions (`ArithmeticProofs.lean`)

Pure-`Init` Lean 4.37.0 proofs of `S1` (`BarrettReduceSound`), `S2`
(`MontgomeryReduceSound`), `S3` (`UnsignedRepSound`), Montgomery domain
constants (`1353`, `1441`), and the exact sharp Barrett `i16` overflow cliff at
`|v| = 31626`.
-/

namespace LibcruxCodeCert.Proofs

open LibcruxCodeCert.Spec

private theorem wrapI16_bounds (x : Int) : fitsI16 (wrapI16 x) := by
  simp only [fitsI16, I16_MIN, I16_MAX, wrapI16]
  split <;> omega

private theorem wrapI16_mod (x : Int) : wrapI16 x % 65536 = x % 65536 := by
  simp only [wrapI16]
  split <;> omega

private theorem wrapI16_eq_self (x : Int) (h : fitsI16 x) : wrapI16 x = x := by
  simp only [fitsI16, I16_MIN, I16_MAX] at h
  simp only [wrapI16]
  split <;> omega

/-- Pure-Init bilinear bound lemma reused across Montgomery, NTT, and basecase proofs:
    if `|a| ≤ A` and `|b| ≤ B`, then `|a * b| ≤ A * B`. -/
theorem mul_absLe {a b A B : Int} (ha : absLe a A) (hb : absLe b B) :
    absLe (a * b) (A * B) := by
  unfold absLe at *
  have h1 : 0 ≤ (A + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have hexp1 : (A + a) * (B - b) + (A - a) * (B + b) = 2 * (A * B - a * b) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]; omega
  have hexp2 : (A + a) * (B + b) + (A - a) * (B - b) = 2 * (A * B + a * b) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]; omega
  constructor <;> omega

/-- Exact sharp bound on `barrett_reduce_element`: for `|v| ≤ 28296`,
    `|result| ≤ 1664`, `|quotient| ≤ 8`, `qProd` fits in `i16`, and
    `result ≡ v (mod 3329)`. -/
theorem barrett_reduce_tight (v : Int) (hv : absLe v BARRETT_INPUT_BOUND) :
    let tr := barrettReduceTrace v
    fitsI16 tr.qProd ∧ absLe tr.quotient 8 ∧ absLe tr.result HALF_MODULUS ∧
    tr.result % FIELD_MODULUS = v % FIELD_MODULUS := by
  simp only [absLe, BARRETT_INPUT_BOUND] at hv
  have hq_rng : -8 ≤ (v * 20159 + 33554432) / 67108864 ∧
      (v * 20159 + 33554432) / 67108864 ≤ 8 := by omega
  have hwrap : wrapI16 ((v * 20159 + 33554432) / 67108864) =
      (v * 20159 + 33554432) / 67108864 := by
    apply wrapI16_eq_self; simp only [fitsI16, I16_MIN, I16_MAX]; omega
  simp only [barrettReduceTrace, fitsI16, I16_MIN, I16_MAX, absLe,
    HALF_MODULUS, FIELD_MODULUS, BARRETT_MULTIPLIER, BARRETT_HALF_R, BARRETT_SHIFT, ashr]
  have hdiv : ((2 ^ 26 : Nat) : Int) = 67108864 := by decide
  simp only [hdiv, hwrap]
  omega

/-- **Headline Theorem 1 (`S1`):** `barrett_reduce_element` satisfies
    `BarrettReduceSound` on `[-28296, 28296]`. -/
theorem barrett_reduce_sound : BarrettReduceSound barrettReduceTrace := by
  intro v hv
  have h := barrett_reduce_tight v hv
  refine ⟨h.1, ?_, h.2.2.2⟩
  simp only [absLe, FIELD_MAX, HALF_MODULUS] at *
  omega

/-- **Headline Theorem 2 (Sharp Barrett `i16` Overflow Cliff):**
    `±31625` is the exact threshold where `quotient * 3329` fits in signed `i16`
    (`±29961`), whereas `±31626` hits `quotient = ±10` and overflows `i16` (`±33290`). -/
theorem barrett_overflow_cliff_at_31626 :
    fitsI16 (barrettReduceTrace 31625).qProd ∧
    ¬ fitsI16 (barrettReduceTrace 31626).qProd ∧
    fitsI16 (barrettReduceTrace (-31625)).qProd ∧
    ¬ fitsI16 (barrettReduceTrace (-31626)).qProd := by
  simp only [fitsI16, I16_MIN, I16_MAX, barrettReduceTrace, FIELD_MODULUS,
    BARRETT_MULTIPLIER, BARRETT_HALF_R, BARRETT_SHIFT, ashr, wrapI16]
  decide

/-- Core exact identity for signed Montgomery reduction:
    `65536 * result = value - kLowI16 * 3329` for all `|value| ≤ 3328 * 65536`. -/
theorem montgomery_exact_identity (v : Int) (hv : absLe v (FIELD_MAX * MONTGOMERY_R)) :
    let tr := montgomeryReduceTrace v
    MONTGOMERY_R * tr.result = v - tr.kLowI16 * FIELD_MODULUS ∧
    fitsI16 tr.kLowI16 ∧ fitsI32 tr.kTimesMod := by
  simp only [absLe, FIELD_MAX, MONTGOMERY_R] at hv
  have hkLow : fitsI16 (montgomeryReduceTrace v).kLowI16 := by
    simp only [montgomeryReduceTrace]
    exact wrapI16_bounds _
  have hmod_k : (montgomeryReduceTrace v).kLowI16 % 65536 = (v * 62209) % 65536 := by
    simp only [montgomeryReduceTrace, Q_INV_MOD_R]
    rw [wrapI16_mod]
    have h1 := wrapI16_mod v
    rw [Int.mul_emod, h1, ← Int.mul_emod]
  have hdiv65536 : (v - (montgomeryReduceTrace v).kLowI16 * 3329) % 65536 = 0 := by
    have hmul : ((montgomeryReduceTrace v).kLowI16 * 3329) % 65536 = v % 65536 := by
      calc
        ((montgomeryReduceTrace v).kLowI16 * 3329) % 65536
            = (((montgomeryReduceTrace v).kLowI16 % 65536) * (3329 % 65536)) % 65536 :=
                Int.mul_emod _ _ _
        _ = (((v * 62209) % 65536) * (3329 % 65536)) % 65536 := by rw [hmod_k]
        _ = ((v * 62209) * 3329) % 65536 := (Int.mul_emod _ _ _).symm
        _ = (v * (62209 * 3329)) % 65536 := by rw [Int.mul_assoc]
        _ = v % 65536 := by
              have hinv : (62209 * 3329 : Int) = 3160 * 65536 + 1 := by omega
              rw [hinv]
              have hexp : v * (3160 * 65536 + 1) = v + (v * 3160) * 65536 := by
                simp only [Int.mul_add, Int.mul_one, Int.mul_assoc]; omega
              rw [hexp, Int.add_mul_emod_self_right]
    omega
  refine ⟨?_, hkLow, ?_⟩
  · simp only [montgomeryReduceTrace, MONTGOMERY_R, FIELD_MODULUS, MONTGOMERY_SHIFT, ashr] at *
    have hpow : ((2 ^ 16 : Nat) : Int) = 65536 := by decide
    rw [hpow]
    have hvh : wrapI16 (v / 65536) = v / 65536 := by
      apply wrapI16_eq_self; simp only [fitsI16, I16_MIN, I16_MAX]; omega
    have hktm_b : fitsI16 ((wrapI16 (wrapI16 v * Q_INV_MOD_R) * 3329) / 65536) := by
      simp only [fitsI16, I16_MIN, I16_MAX] at hkLow ⊢; omega
    have hc : wrapI16 ((wrapI16 (wrapI16 v * Q_INV_MOD_R) * 3329) / 65536) =
        (wrapI16 (wrapI16 v * Q_INV_MOD_R) * 3329) / 65536 :=
      wrapI16_eq_self _ hktm_b
    rw [hvh, hc]
    omega
  · simp only [montgomeryReduceTrace, fitsI32, I32_MIN, I32_MAX, FIELD_MODULUS] at *
    simp only [fitsI16, I16_MIN, I16_MAX] at hkLow
    omega

/-- **Headline Theorem 3 (`S2`):** `montgomery_reduce_element` satisfies
    `MontgomeryReduceSound` (exact mod-3329 reduction by `R^{-1} = 169` and both
    the `4993` and tight `3328` output bounds). -/
theorem montgomery_reduce_sound : MontgomeryReduceSound montgomeryReduceElement := by
  intro v hv
  have hid := montgomery_exact_identity v hv
  have heq : 65536 * montgomeryReduceElement v = v - (montgomeryReduceTrace v).kLowI16 * 3329 :=
    hid.1
  have hkLow : fitsI16 (montgomeryReduceTrace v).kLowI16 := hid.2.1
  simp only [fitsI16, I16_MIN, I16_MAX] at hkLow
  simp only [absLe, FIELD_MAX, MONTGOMERY_R, HALF_MODULUS_CEIL, FIELD_MODULUS,
    MONT_R_INV_MOD_Q] at hv ⊢
  refine ⟨by omega, fun hv2 => by omega, ?_⟩
  have h1 : montgomeryReduceElement v - v * 169 =
      -((3327 * montgomeryReduceElement v + (montgomeryReduceTrace v).kLowI16 * 169) * 3329) := by
    omega
  omega

/-- **Headline Theorem 4:** `montgomery_multiply_fe_by_fer` satisfies `|res| ≤ 3328`
    and `res ≡ fe * fer * 169 (mod 3329)` for any `fe : i16` and `|fer| ≤ 1664`. -/
theorem montgomery_multiply_fe_by_fer_sound (fe fer : Int)
    (hfe : fitsI16 fe) (hfer : absLe fer HALF_MODULUS) :
    let r := montgomeryMultiplyFeByFer fe fer
    fitsI32 (fe * fer) ∧ absLe r FIELD_MAX ∧
    r % FIELD_MODULUS = (fe * fer * MONT_R_INV_MOD_Q) % FIELD_MODULUS := by
  have hfe_abs : absLe fe 32768 := by
    simp only [fitsI16, I16_MIN, I16_MAX] at hfe
    simp only [absLe]; omega
  have hprod_mul : absLe (fe * fer) (32768 * HALF_MODULUS) := mul_absLe hfe_abs hfer
  have hprod_bound : absLe (fe * fer) (FIELD_MAX * 32768) := by
    simp only [absLe, FIELD_MAX, HALF_MODULUS] at hprod_mul ⊢; omega
  have hprod_wide : absLe (fe * fer) (FIELD_MAX * MONTGOMERY_R) := by
    simp only [absLe, FIELD_MAX, MONTGOMERY_R] at hprod_bound ⊢; omega
  have hm := montgomery_reduce_sound (fe * fer) hprod_wide
  refine ⟨?_, hm.2.1 hprod_bound, hm.2.2⟩
  simp only [fitsI32, I32_MIN, I32_MAX]
  simp only [absLe, FIELD_MAX] at hprod_bound
  omega

/-- **Headline Theorem 5 (`S3`):** `to_unsigned_representative` and
    `cond_subtract_3329` both map into canonical `[0, 3328]` preserving `mod 3329`. -/
theorem unsigned_rep_and_cond_sub_sound :
    UnsignedRepSound toUnsignedRepresentativeElem condSubtract3329Elem := by
  constructor
  · intro x hx
    simp only [absLe, FIELD_MAX] at hx
    simp only [toUnsignedRepresentativeElem, FIELD_MODULUS, FIELD_MAX, ashr]
    have hpow : ((2 ^ 15 : Nat) : Int) = 32768 := by decide
    simp only [hpow]
    split <;> omega
  · intro x hx0 hx1
    simp only [condSubtract3329Elem, FIELD_MODULUS, FIELD_MAX]
    by_cases hge : x ≥ 3329 <;> simp [hge] <;> omega

/-- **Headline Theorem 6 (Montgomery Domain Constants):**
    `toStandardDomainElem` (`* 1353 * 169`) maps `x * R^{-1}` back to `x (mod 3329)`,
    and `INV_NTT_MONT_FACTOR = 1441` satisfies `128 * (1441 * 169) ≡ 65536 (mod 3329)`,
    canceling both the inverse-NTT `128` factor and Montgomery `R^{-1}` in one multiply. -/
theorem montgomery_domain_constants_sound (x : Int) (hx : fitsI16 x) :
    absLe (toStandardDomainElem x) FIELD_MAX ∧
    (toStandardDomainElem x) % FIELD_MODULUS = (x * MONTGOMERY_R) % FIELD_MODULUS ∧
    (128 * INV_NTT_MONT_FACTOR * MONT_R_INV_MOD_Q) % FIELD_MODULUS =
      MONTGOMERY_R % FIELD_MODULUS := by
  have hm := montgomery_multiply_fe_by_fer_sound x MONTGOMERY_R_SQUARED_MOD_Q hx
    (by simp only [absLe, MONTGOMERY_R_SQUARED_MOD_Q, HALF_MODULUS]; omega)
  refine ⟨hm.2.1, ?_, ?_⟩
  · have hmod := hm.2.2
    simp only [toStandardDomainElem, MONTGOMERY_R_SQUARED_MOD_Q, MONT_R_INV_MOD_Q,
      FIELD_MODULUS, MONTGOMERY_R] at hmod ⊢
    rw [hmod]
    have hdiff : x * 1353 * 169 - x * 65536 = (x * 49) * 3329 := by omega
    omega
  · decide

end LibcruxCodeCert.Proofs
