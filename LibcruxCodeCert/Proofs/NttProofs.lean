import LibcruxCodeCert.Spec.SecuritySpec
import LibcruxCodeCert.Proofs.ArithmeticProofs

/-!
# Soundness Proofs for ML-KEM NTT, Inverse NTT, Twiddle Table & Basecase Multiply (`NttProofs.lean`)

Pure-`Init` Lean 4.37.0 proofs of `S6` (`NttCoreSound`), full 128-entry
`ZETAS_TIMES_MONTGOMERY_R` FIPS 203 table verification, 7-layer forward/inverse
NTT overflow-freedom (including the sharp `η ≤ 3` vs. hax-lax `7` bound analysis),
and `ntt_multiply_binomials` `i32` overflow-freedom.
-/

namespace LibcruxCodeCert.Proofs

open LibcruxCodeCert.Spec

/-- **Headline Theorem 11 (128-Entry Twiddle Table Verification):**
    Every one of the 128 entries of `ZETAS_TIMES_MONTGOMERY_R` (`polynomial.rs:3-17`)
    equals `17^{BitRev_7(i)} * 2^{16} mod^{±} 3329` and satisfies `|ζ_i| ≤ 1664`. -/
theorem zetas_table_exact_and_bounded :
    ZETAS_TIMES_MONTGOMERY_R.length = 128 ∧
    (List.range 128).all (fun i =>
      match ZETAS_TIMES_MONTGOMERY_R[i]? with
      | some z => (z == expectedZetaMont i) && (-1664 ≤ z) && (z ≤ 1664)
      | none => false) = true := by
  cbv

/-- Forward butterfly `ntt_step` exact algebra and `+3328` bound propagation. -/
theorem ntt_butterfly_sound (a b z B : Int)
    (ha : absLe a B) (_hb : absLe b B) (hz : absLe z HALF_MODULUS)
    (hbi16 : fitsI16 b) :
    let (a', b') := nttButterfly a b z
    absLe a' (B + FIELD_MAX) ∧ absLe b' (B + FIELD_MAX) ∧
    a' % FIELD_MODULUS = (a + b * z * MONT_R_INV_MOD_Q) % FIELD_MODULUS ∧
    b' % FIELD_MODULUS = (a - b * z * MONT_R_INV_MOD_Q) % FIELD_MODULUS := by
  have hm := montgomery_multiply_fe_by_fer_sound b z hbi16 hz
  simp only [nttButterfly]
  have hmb : absLe (montgomeryMultiplyFeByFer b z) FIELD_MAX := hm.2.1
  have hmod : montgomeryMultiplyFeByFer b z % FIELD_MODULUS =
      (b * z * MONT_R_INV_MOD_Q) % FIELD_MODULUS := hm.2.2
  simp only [absLe, FIELD_MAX, FIELD_MODULUS, MONT_R_INV_MOD_Q] at ha hmb hmod ⊢
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have h1 : (a + montgomeryMultiplyFeByFer b z) % 3329 =
        (a % 3329 + montgomeryMultiplyFeByFer b z % 3329) % 3329 := Int.add_emod _ _ _
    have h2 : (a + b * z * 169) % 3329 =
        (a % 3329 + (b * z * 169) % 3329) % 3329 := Int.add_emod _ _ _
    rw [h1, h2, hmod]
  · have h1 : (a - montgomeryMultiplyFeByFer b z) % 3329 =
        (a % 3329 - montgomeryMultiplyFeByFer b z % 3329) % 3329 := Int.sub_emod _ _ _
    have h2 : (a - b * z * 169) % 3329 =
        (a % 3329 - (b * z * 169) % 3329) % 3329 := Int.sub_emod _ _ _
    rw [h1, h2, hmod]

/-- **Headline Theorem 12 (`inv_ntt_step` Soundness):**
    For `|a|, |b| ≤ 4 * 3328 = 13312` and `|z| ≤ 1664`, `b + a` and `b - a` fit in `i16`,
    `|b + a| ≤ 28296` (Barrett-safe), outputs satisfy `|o0|, |o1| ≤ 3328`, and match
    exact Gentleman-Sande mod-3329 semantics. -/
theorem inv_ntt_butterfly_sound (a b z : Int)
    (ha : absLe a (4 * FIELD_MAX)) (hb : absLe b (4 * FIELD_MAX))
    (hz : absLe z HALF_MODULUS) :
    let (o0, o1) := invNttButterfly a b z
    fitsI16 (b + a) ∧ fitsI16 (b - a) ∧
    absLe (b + a) BARRETT_INPUT_BOUND ∧
    absLe o0 FIELD_MAX ∧ absLe o1 FIELD_MAX ∧
    o0 % FIELD_MODULUS = (b + a) % FIELD_MODULUS ∧
    o1 % FIELD_MODULUS = ((b - a) * z * MONT_R_INV_MOD_Q) % FIELD_MODULUS := by
  simp only [absLe, FIELD_MAX, HALF_MODULUS] at ha hb hz
  have hsum_b : absLe (b + a) BARRETT_INPUT_BOUND := by
    simp only [absLe, BARRETT_INPUT_BOUND]; omega
  have hdiff_i16 : fitsI16 (b - a) := by
    simp only [fitsI16, I16_MIN, I16_MAX]; omega
  have hbar := barrett_reduce_sound (b + a) hsum_b
  have hmont := montgomery_multiply_fe_by_fer_sound (b - a) z hdiff_i16
    (by simp only [absLe, HALF_MODULUS]; omega)
  simp only [invNttButterfly, barrettReduceElement]
  refine ⟨by simp only [fitsI16, I16_MIN, I16_MAX]; omega, hdiff_i16, hsum_b,
          hbar.2.1, hmont.2.1, hbar.2.2, hmont.2.2⟩

/-- **Headline Theorem 13 (`ntt_multiply_binomials` Soundness & `i32` Overflow Freedom):**
    For all `|a0|, |a1|, |b0|, |b1| ≤ 3328` and `|z| ≤ 1664`, every intermediate
    32-bit product/sum in `ntt_multiply_binomials` fits in `i32`, outputs satisfy
    `|c0|, |c1| ≤ 3328`, and match FIPS 203 Algorithm 11 in Montgomery form mod `3329`. -/
theorem ntt_multiply_binomials_sound (a0 a1 b0 b1 z : Int)
    (ha0 : absLe a0 FIELD_MAX) (ha1 : absLe a1 FIELD_MAX)
    (hb0 : absLe b0 FIELD_MAX) (hb1 : absLe b1 FIELD_MAX)
    (hz : absLe z HALF_MODULUS) :
    let tr := nttMultiplyBinomialsTrace a0 a1 b0 b1 z
    fitsI32 tr.a0b0 ∧ fitsI32 tr.a1b1 ∧ fitsI32 tr.a1b1Zeta ∧
    fitsI32 tr.sum0 ∧ fitsI32 tr.a0b1 ∧ fitsI32 tr.a1b0 ∧ fitsI32 tr.sum1 ∧
    absLe tr.c0 FIELD_MAX ∧ absLe tr.c1 FIELD_MAX ∧
    tr.c0 % FIELD_MODULUS =
      ((a0 * b0 + a1 * b1 * z * MONT_R_INV_MOD_Q) * MONT_R_INV_MOD_Q) % FIELD_MODULUS ∧
    tr.c1 % FIELD_MODULUS =
      ((a0 * b1 + a1 * b0) * MONT_R_INV_MOD_Q) % FIELD_MODULUS := by
  have ha0b0 : absLe (a0 * b0) (FIELD_MAX * FIELD_MAX) := mul_absLe ha0 hb0
  have ha1b1 : absLe (a1 * b1) (FIELD_MAX * FIELD_MAX) := mul_absLe ha1 hb1
  have ha0b1 : absLe (a0 * b1) (FIELD_MAX * FIELD_MAX) := mul_absLe ha0 hb1
  have ha1b0 : absLe (a1 * b0) (FIELD_MAX * FIELD_MAX) := mul_absLe ha1 hb0
  have ha1b1_w : absLe (a1 * b1) (FIELD_MAX * MONTGOMERY_R) := by
    simp only [absLe, FIELD_MAX, MONTGOMERY_R] at ha1b1 ⊢; omega
  have ha1b1_t : absLe (a1 * b1) (FIELD_MAX * 32768) := by
    simp only [absLe, FIELD_MAX] at ha1b1 ⊢; omega
  have hm1 := montgomery_reduce_sound (a1 * b1) ha1b1_w
  have hm1_b : absLe (montgomeryReduceElement (a1 * b1)) FIELD_MAX := hm1.2.1 ha1b1_t
  have hm1_mod : montgomeryReduceElement (a1 * b1) % FIELD_MODULUS =
      (a1 * b1 * MONT_R_INV_MOD_Q) % FIELD_MODULUS := hm1.2.2
  have ha1b1z : absLe (montgomeryReduceElement (a1 * b1) * z) (FIELD_MAX * HALF_MODULUS) :=
    mul_absLe hm1_b hz
  have hsum0_t : absLe (a0 * b0 + montgomeryReduceElement (a1 * b1) * z) (FIELD_MAX * 32768) := by
    simp only [absLe, FIELD_MAX, HALF_MODULUS] at ha0b0 ha1b1z ⊢; omega
  have hsum0_w : absLe (a0 * b0 + montgomeryReduceElement (a1 * b1) * z)
      (FIELD_MAX * MONTGOMERY_R) := by
    simp only [absLe, FIELD_MAX, MONTGOMERY_R] at hsum0_t ⊢; omega
  have hm0 := montgomery_reduce_sound (a0 * b0 + montgomeryReduceElement (a1 * b1) * z) hsum0_w
  have hsum1_t : absLe (a0 * b1 + a1 * b0) (FIELD_MAX * 32768) := by
    simp only [absLe, FIELD_MAX] at ha0b1 ha1b0 ⊢; omega
  have hsum1_w : absLe (a0 * b1 + a1 * b0) (FIELD_MAX * MONTGOMERY_R) := by
    simp only [absLe, FIELD_MAX, MONTGOMERY_R] at hsum1_t ⊢; omega
  have hm2 := montgomery_reduce_sound (a0 * b1 + a1 * b0) hsum1_w
  simp only [nttMultiplyBinomialsTrace]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hm0.2.1 hsum0_t, hm2.2.1 hsum1_t, ?_, hm2.2.2⟩
  · simp only [fitsI32, I32_MIN, I32_MAX]; simp only [absLe, FIELD_MAX] at ha0b0; omega
  · simp only [fitsI32, I32_MIN, I32_MAX]; simp only [absLe, FIELD_MAX] at ha1b1; omega
  · simp only [fitsI32, I32_MIN, I32_MAX]; simp only [absLe, FIELD_MAX, HALF_MODULUS] at ha1b1z; omega
  · simp only [fitsI32, I32_MIN, I32_MAX]; simp only [absLe, FIELD_MAX] at hsum0_t; omega
  · simp only [fitsI32, I32_MIN, I32_MAX]; simp only [absLe, FIELD_MAX] at ha0b1; omega
  · simp only [fitsI32, I32_MIN, I32_MAX]; simp only [absLe, FIELD_MAX] at ha1b0; omega
  · simp only [fitsI32, I32_MIN, I32_MAX]; simp only [absLe, FIELD_MAX] at hsum1_t; omega
  · rw [hm0.2.2]
    simp only [FIELD_MODULUS, MONT_R_INV_MOD_Q] at hm1_mod ⊢
    have hmul_z : (montgomeryReduceElement (a1 * b1) * z) % 3329 =
        (a1 * b1 * z * 169) % 3329 := by
      calc
        (montgomeryReduceElement (a1 * b1) * z) % 3329
            = ((montgomeryReduceElement (a1 * b1) % 3329) * (z % 3329)) % 3329 := Int.mul_emod _ _ _
        _ = (((a1 * b1 * 169) % 3329) * (z % 3329)) % 3329 := by rw [hm1_mod]
        _ = ((a1 * b1 * 169) * z) % 3329 := (Int.mul_emod _ _ _).symm
        _ = (a1 * b1 * z * 169) % 3329 := by
              have : a1 * b1 * 169 * z = a1 * b1 * z * 169 := by
                rw [Int.mul_assoc (a1 * b1) 169 z, Int.mul_comm 169 z, ← Int.mul_assoc]
              rw [this]
    calc
      ((a0 * b0 + montgomeryReduceElement (a1 * b1) * z) * 169) % 3329
          = (((a0 * b0 + montgomeryReduceElement (a1 * b1) * z) % 3329) * (169 % 3329)) % 3329 :=
              Int.mul_emod _ _ _
      _ = (((a0 * b0 % 3329 + (montgomeryReduceElement (a1 * b1) * z) % 3329) % 3329) *
              (169 % 3329)) % 3329 := by rw [Int.add_emod]
      _ = (((a0 * b0 % 3329 + (a1 * b1 * z * 169) % 3329) % 3329) *
              (169 % 3329)) % 3329 := by rw [hmul_z]
      _ = (((a0 * b0 + a1 * b1 * z * 169) % 3329) * (169 % 3329)) % 3329 := by rw [← Int.add_emod]
      _ = ((a0 * b0 + a1 * b1 * z * 169) * 169) % 3329 := (Int.mul_emod _ _ _).symm

/-- **Headline Theorem 14 (7-Layer Forward NTT & Inverse NTT Overflow-Freedom):**
    Certifies the full 7-layer coefficient bound trajectories of both forward NTTs
    (`ntt_vector_u` and `ntt_binomially_sampled_ring_element`) and `invert_ntt_montgomery`. -/
theorem ntt_7layer_bounds_sound :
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
    (∀ k : Nat, (k = 2 ∨ k = 3 ∨ k = 4) → invNttInputBound k ≤ 4 * FIELD_MAX) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · intro a b ha hb
    simp only [nttLayer7Unreduced, absLe, FIELD_MODULUS] at ha hb ⊢
    exact ⟨by omega, by omega, trivial, trivial⟩
  · intro k hk
    simp only [invNttInputBound, FIELD_MAX]
    rcases hk with rfl | rfl | rfl <;> omega

/-- **Headline Theorem 14b (`S6` Combined NTT Core Soundness):**
    Combines forward butterfly, inverse butterfly, and basecase binomial multiply
    into the Tier-1 `NttCoreSound` specification. -/
theorem ntt_core_sound :
    NttCoreSound nttButterfly invNttButterfly nttMultiplyBinomials := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b z B ha hb hbi16 hz
    exact ntt_butterfly_sound a b z B ha hb hz hbi16
  · intro a b z ha hb hz
    have h := inv_ntt_butterfly_sound a b z ha hb hz
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · intro a0 a1 b0 b1 z ha0 ha1 hb0 hb1 hz
    have h := ntt_multiply_binomials_sound a0 a1 b0 b1 z ha0 ha1 hb0 hb1 hz
    simp only [nttMultiplyBinomials]
    exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

end LibcruxCodeCert.Proofs
