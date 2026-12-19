import LibcruxCodeCert.Spec.SecuritySpec

/-!
# Soundness Proofs for 12-Bit Serialization, FIPS 203 Modulus Check, Constant-Time FO & Incremental Guards (`SerializeAndCtProofs.lean`)

Pure-`Init` Lean 4.37.0 proofs of `S7` (`PkModulusCheckSound`), `S8`
(`CtFoSelectSound`), `S9` (`IncrementalGuardSound`), `serialize_12`/`deserialize_12`
bijection, and `rej_sample` soundness.
-/

namespace LibcruxCodeCert.Proofs

open LibcruxCodeCert.Spec

/-- **Headline Theorem 15 (`serialize_12` / `deserialize_12` Exact Bijection):**
    `serialize12Pair` and `deserialize12Pair` form an exact bijection between
    `[0, 4095]^2` and `[0, 255]^3`. -/
theorem serialize12_deserialize12_bijection :
    (∀ v0 v1 : Nat, v0 < 4096 → v1 < 4096 →
      let (b0, b1, b2) := serialize12Pair v0 v1
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ deserialize12Pair b0 b1 b2 = (v0, v1)) ∧
    (∀ b0 b1 b2 : Nat, b0 < 256 → b1 < 256 → b2 < 256 →
      let (v0, v1) := deserialize12Pair b0 b1 b2
      v0 < 4096 ∧ v1 < 4096 ∧ serialize12Pair v0 v1 = (b0, b1, b2)) := by
  constructor
  · intro v0 v1 hv0 hv1
    simp only [serialize12Pair, deserialize12Pair]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact Prod.ext (by omega) (by omega)
  · intro b0 b1 b2 hb0 hb1 hb2
    simp only [deserialize12Pair, serialize12Pair]
    refine ⟨by omega, by omega, ?_⟩
    exact Prod.ext (by omega) (by dsimp only; exact Prod.ext (by omega) (by omega))

/-- **Headline Theorem 16 (`S7` — FIPS 203 §7.2 Public-Key Modulus Check Soundness):**
    `ind_cca::validate_public_key`'s roundtrip check (`validatePkTriple`) returns `true`
    on a 3-byte block iff both decoded 12-bit coefficients are strictly `< 3329`
    (and agrees identically with `incremental::types::coefficients_below_q`). -/
theorem validate_pk_modulus_check_sound :
    PkModulusCheckSound validatePkTriple ∧
    (∀ b0 b1 b2 : Nat, b0 < 256 → b1 < 256 → b2 < 256 →
      validatePkTriple b0 b1 b2 = coefficientsBelowQTriple b0 b1 b2) := by
  have hS7 : PkModulusCheckSound validatePkTriple := by
    intro b0 b1 b2 hb0 hb1 hb2
    simp only [validatePkTriple, deserialize12Pair, serialize12Pair, FIELD_MODULUS_NAT]
    constructor
    · intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨h0, h1⟩, h2⟩
      by_cases hc0 : b1 % 16 * 256 + b0 % 256 ≥ 3329 <;>
        by_cases hc1 : b2 % 256 * 16 + b1 / 16 % 16 ≥ 3329 <;>
        simp [hc0, hc1] at h0 h1 h2 <;> omega
    · intro ⟨h0, h1⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      have hn0 : ¬ (b1 % 16 * 256 + b0 % 256 ≥ 3329) := by omega
      have hn1 : ¬ (b2 % 256 * 16 + b1 / 16 % 16 ≥ 3329) := by omega
      simp [hn0, hn1]
      omega
  refine ⟨hS7, ?_⟩
  intro b0 b1 b2 hb0 hb1 hb2
  have hiff := hS7 b0 b1 b2 hb0 hb1 hb2
  simp only [coefficientsBelowQTriple, deserialize12Pair, FIELD_MODULUS_NAT] at hiff ⊢
  cases hv : validatePkTriple b0 b1 b2
  · rw [hv] at hiff
    simp only [Bool.false_eq_true] at hiff
    cases hc : (decide (b1 % 16 * 256 + b0 % 256 < 3329) &&
        decide (b2 % 256 * 16 + b1 / 16 % 16 < 3329))
    · exact hc.symm
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact False.elim (hiff.mpr hc)
  · rw [hv] at hiff
    have hlt := hiff.mp rfl
    simp [hlt.1, hlt.2]

/-- **Headline Theorem 17 (FIPS 203 Rejection Sampling Soundness):**
    Every element appended by `rejSampleTriple` is strictly `< 3329`, and the output
    length never exceeds `16` when the input accumulator has length `≤ 16`. -/
theorem rej_sample_triple_sound (b0 b1 b2 : Nat) (acc : List Nat)
    (hacc_len : acc.length ≤ 16)
    (hacc_lt : ∀ x ∈ acc, x < FIELD_MODULUS_NAT) :
    let out := rejSampleTriple b0 b1 b2 acc
    out.length ≤ 16 ∧ (∀ x ∈ out, x < FIELD_MODULUS_NAT) := by
  simp only [rejSampleTriple]
  split
  · rename_i h1
    split
    · rename_i h2
      refine ⟨by simp at h2 ⊢; omega, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | rfl
      · exact hacc_lt x hx
      · exact h1.1
      · exact h2.1
    · refine ⟨by simp; omega, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hacc_lt x hx
      · exact h1.1
  · split
    · rename_i h2
      refine ⟨by simp; omega, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hacc_lt x hx
      · exact h2.1
    · exact ⟨hacc_len, hacc_lt⟩

/-- Exact algebraic proof of `inz` (`constant_time_ops.rs:53-67`) for every `v : UInt8`:
    for `v = 0`, `((!0u16).wrapping_add(1) >> 8) & 1 = 0`;
    for `1 ≤ v ≤ 255`, `(65536 - v) / 256 = 255`, and `255 & 1 = 1`. -/
theorem ct_inz_sound (v : UInt8) :
    ctInzU8 v = if v = 0 then 0 else 1 := by
  by_cases hv : v = 0
  · subst hv; decide
  · simp only [hv, ↓reduceIte, ctInzU8]
    have hv_lt : v.toNat < 256 := v.toNat_lt
    have hv_pos : 0 < v.toNat := by
      cases h : v.toNat with
      | zero => exact False.elim (hv (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h))))
      | succ _ => omega
    have hnot : (~~~v.toUInt16).toNat = 65535 - v.toNat := by
      have h1 : (~~~v.toUInt16).toNat = (~~~v.toUInt16.toBitVec).toNat := rfl
      rw [h1, BitVec.toNat_not]
      have hv16 : v.toUInt16.toBitVec.toNat = v.toNat := by simp
      rw [hv16]
    have hadd : (~~~v.toUInt16 + 1).toNat = 65536 - v.toNat := by
      have h1 : (~~~v.toUInt16 + 1).toNat = ((~~~v.toUInt16).toNat + 1) % 65536 := by
        simp [UInt16.toNat_add]
      rw [h1, hnot]; omega
    have hshr : ((~~~v.toUInt16 + 1) >>> 8).toNat = 255 := by
      have h1 : ((~~~v.toUInt16 + 1) >>> 8).toNat = (~~~v.toUInt16 + 1).toNat / 256 := by
        simp [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      rw [h1, hadd]; omega
    have hbyte : (((~~~v.toUInt16 + 1) >>> 8).toUInt8) = 255 := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      have h1 : (((~~~v.toUInt16 + 1) >>> 8).toUInt8).toNat =
          ((~~~v.toUInt16 + 1) >>> 8).toNat % 256 := by
        simp [UInt16.toNat_toUInt8]
      rw [show (((~~~v.toUInt16 + 1) >>> 8).toUInt8).toBitVec.toNat =
          (((~~~v.toUInt16 + 1) >>> 8).toUInt8).toNat from rfl]
      rw [h1, hshr]
      decide
    rw [hbyte]
    decide

private theorem ctSelectByte_zero (a b : UInt8) :
    ctSelectByte a b 0 = a := by
  simp only [ctSelectByte]
  have hz : ctInzU8 0 = 0 := by decide
  rw [hz]
  have hmask : ((0 : UInt8) - 1) = 255 := by decide
  have hnmask : ~~~(255 : UInt8) = 0 := by decide
  rw [hmask, hnmask]
  apply UInt8.eq_of_toBitVec_eq
  have hor : (a.toBitVec &&& 255#8) ||| (b.toBitVec &&& 0#8) = a.toBitVec &&& BitVec.allOnes 8 := by
    have h0 : b.toBitVec &&& 0#8 = 0#8 := BitVec.and_zero
    rw [h0, BitVec.or_zero]
    rfl
  rw [show (a &&& (255 : UInt8) ||| b &&& (0 : UInt8)).toBitVec =
      (a.toBitVec &&& 255#8) ||| (b.toBitVec &&& 0#8) from rfl, hor, BitVec.and_allOnes]

private theorem ctSelectByte_nonzero (a b s : UInt8) (hs : s ≠ 0) :
    ctSelectByte a b s = b := by
  simp only [ctSelectByte]
  have hnz : ctInzU8 s = 1 := by
    rw [ct_inz_sound]; simp [hs]
  rw [hnz]
  have hmask : ((1 : UInt8) - 1) = 0 := by decide
  have hnmask : ~~~(0 : UInt8) = 255 := by decide
  rw [hmask, hnmask]
  apply UInt8.eq_of_toBitVec_eq
  have hor : (a.toBitVec &&& 0#8) ||| (b.toBitVec &&& 255#8) = b.toBitVec &&& BitVec.allOnes 8 := by
    have h0 : a.toBitVec &&& 0#8 = 0#8 := BitVec.and_zero
    rw [h0, BitVec.zero_or]
    rfl
  rw [show (a &&& (0 : UInt8) ||| b &&& (255 : UInt8)).toBitVec =
      (a.toBitVec &&& 0#8) ||| (b.toBitVec &&& 255#8) from rfl, hor, BitVec.and_allOnes]

private theorem uint8_or_eq_zero {x y : UInt8} : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hb : (x.toBitVec ||| y.toBitVec) = 0#8 := by
      have := congrArg UInt8.toBitVec h; simpa using this
    have hx : x.toBitVec = 0#8 := by
      ext i; have hi := congrArg (fun bv => bv[i]) hb; simp at hi ⊢; exact hi.1
    have hy : y.toBitVec = 0#8 := by
      ext i; have hi := congrArg (fun bv => bv[i]) hb; simp at hi ⊢; exact hi.2
    exact ⟨UInt8.eq_of_toBitVec_eq hx, UInt8.eq_of_toBitVec_eq hy⟩
  · rintro ⟨rfl, rfl⟩; decide

private theorem uint8_xor_eq_zero {x y : UInt8} : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    have hb : (x.toBitVec ^^^ y.toBitVec) = 0#8 := by
      have := congrArg UInt8.toBitVec h; simpa using this
    apply UInt8.eq_of_toBitVec_eq
    ext i
    have hi := congrArg (fun bv => bv[i]) hb
    simp at hi
    exact hi
  · rintro rfl
    apply UInt8.eq_of_toBitVec_eq; simp

private theorem ctCompareAcc_eq_zero :
    ∀ (xs ys : List UInt8) (r : UInt8),
      xs.length = ys.length →
      (ctCompareAcc xs ys r = 0 ↔ r = 0 ∧ xs = ys)
  | [], [], r, _ => by simp [ctCompareAcc]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | x :: xs, y :: ys, r, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [ctCompareAcc]
      rw [ctCompareAcc_eq_zero xs ys (r ||| (x ^^^ y)) hlen]
      rw [uint8_or_eq_zero, uint8_xor_eq_zero]
      constructor
      · rintro ⟨⟨hr, rfl⟩, rfl⟩; exact ⟨hr, rfl⟩
      · rintro ⟨hr, hcons⟩
        injection hcons with hxy htl
        exact ⟨⟨hr, hxy⟩, htl⟩

private theorem ctSelectBytes_zero :
    ∀ (lhs rhs : List UInt8), lhs.length = rhs.length → ctSelectBytes lhs rhs 0 = lhs
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih := ctSelectBytes_zero as bs h
      change ctSelectByte a b 0 :: ctSelectBytes as bs 0 = a :: as
      rw [ctSelectByte_zero, ih]

private theorem ctSelectBytes_nonzero :
    ∀ (lhs rhs : List UInt8) (s : UInt8),
      lhs.length = rhs.length → s ≠ 0 → ctSelectBytes lhs rhs s = rhs
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | a :: as, b :: bs, s, h, hs => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih := ctSelectBytes_nonzero as bs s h hs
      change ctSelectByte a b s :: ctSelectBytes as bs s = b :: bs
      rw [ctSelectByte_nonzero a b s hs, ih]

/-- **Headline Theorem 18 (`S8` — Constant-Time Fujisaki-Okamoto Implicit Rejection Soundness):**
    `compare_ciphertexts_select_shared_secret_in_constant_time` returns `lhsS` iff
    `lhsC = rhsC` and `rhsS` otherwise, across arbitrary equal-length ciphertexts & secrets. -/
theorem ct_compare_select_sound : CtFoSelectSound ctCompareSelect := by
  intro lhsC rhsC lhsS rhsS hlenC hlenS
  simp only [ctCompareSelect, ctCompareCiphertexts]
  have hacc := ctCompareAcc_eq_zero lhsC rhsC 0 hlenC
  rw [ct_inz_sound]
  by_cases heq : lhsC = rhsC
  · have hzero : ctCompareAcc lhsC rhsC 0 = 0 := hacc.mpr ⟨rfl, heq⟩
    have hite1 : (if ctCompareAcc lhsC rhsC 0 = 0 then (0 : UInt8) else 1) = 0 := by
      rw [hzero]; rfl
    have hite2 : (if lhsC = rhsC then lhsS else rhsS) = lhsS :=
      ite_eq_left_iff.mpr (fun h => False.elim (h heq))
    rw [hite1, hite2]
    exact ctSelectBytes_zero lhsS rhsS hlenS
  · have hnz : ctCompareAcc lhsC rhsC 0 ≠ 0 := fun h => heq (hacc.mp h).2
    have h1ne0 : (1 : UInt8) ≠ 0 := by decide
    have hite1 : (if ctCompareAcc lhsC rhsC 0 = 0 then (0 : UInt8) else 1) = 1 :=
      ite_eq_right_iff.mpr (fun h => False.elim (hnz h))
    have hite2 : (if lhsC = rhsC then lhsS else rhsS) = rhsS :=
      ite_eq_right_iff.mpr (fun h => False.elim (heq h))
    rw [hite1, hite2]
    exact ctSelectBytes_nonzero lhsS rhsS 1 hlenS h1ne0

/-- Exact soundness of `i16s_in_range`'s sign-bit check (`ind_cca/incremental/types.rs:68-77`):
    both `i32` differences `x - lo` and `hi - x` fit in `i32` without overflow, and the
    check returns `true` iff `lo ≤ x ∧ x ≤ hi`. -/
theorem i16_in_range_sign_bit_sound (x lo hi : Int)
    (hx : fitsI16 x) (hlo : fitsI16 lo) (hhi : fitsI16 hi) :
    fitsI32 (x - lo) ∧ fitsI32 (hi - x) ∧
    (i16InRangeSignBit x lo hi = true ↔ lo ≤ x ∧ x ≤ hi) := by
  simp only [fitsI16, I16_MIN, I16_MAX] at hx hlo hhi
  simp only [fitsI32, I32_MIN, I32_MAX, i16InRangeSignBit]
  refine ⟨by omega, by omega, ?_⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or]
  omega

/-- **Headline Theorem 19 (`S9` — Incremental Deserialization Bounds & Public-Key Hash Binding):**
    `KeyPair::from_bytes` and `EncapsState::try_from_bytes` (hardened by commits
    `ed223354be` & `76d020612c`) enforce canonical `< q` public keys, `[-3328, 3328]`
    secrets/NTT states, `[0, 3328]` matrix entries, `[-2, 2]` `error2` entries, and
    exact `H(ek) = pk1.hash` binding. -/
theorem incremental_guard_sound :
    IncrementalGuardSound validateIncrementalKeyPair validateEncapsState := by
  constructor
  · intro kp hpk2_b hsk_b hmat_b hval
    simp only [validateIncrementalKeyPair, i16sInRangeList, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq] at hval
    rcases hval with ⟨⟨⟨hpk2, hsk⟩, hmat⟩, hhash⟩
    refine ⟨?_, ?_, ?_, hhash⟩
    · intro t ht
      have hok := hpk2 t ht
      simp only [coefficientsBelowQTriple, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok
    · intro x hx
      have hok := hsk x hx
      exact (i16_in_range_sign_bit_sound x (-FIELD_MAX) FIELD_MAX (hsk_b x hx)
        (by simp only [fitsI16, I16_MIN, I16_MAX, FIELD_MAX]; omega)
        (by simp only [fitsI16, I16_MIN, I16_MAX, FIELD_MAX]; omega)).2.2.mp hok
    · intro x hx
      have hok := hmat x hx
      exact (i16_in_range_sign_bit_sound x 0 FIELD_MAX (hmat_b x hx)
        (by simp only [fitsI16, I16_MIN, I16_MAX]; omega)
        (by simp only [fitsI16, I16_MIN, I16_MAX, FIELD_MAX]; omega)).2.2.mp hok
  · intro r e2 hr_b he2_b hval
    simp only [validateEncapsState, i16sInRangeList, Bool.and_eq_true, List.all_eq_true] at hval
    rcases hval with ⟨hr, he2⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (i16_in_range_sign_bit_sound x (-FIELD_MAX) FIELD_MAX (hr_b x hx)
        (by simp only [fitsI16, I16_MIN, I16_MAX, FIELD_MAX]; omega)
        (by simp only [fitsI16, I16_MIN, I16_MAX, FIELD_MAX]; omega)).2.2.mp (hr x hx)
    · intro x hx
      exact (i16_in_range_sign_bit_sound x (-2) 2 (he2_b x hx)
        (by simp only [fitsI16, I16_MIN, I16_MAX]; omega)
        (by simp only [fitsI16, I16_MIN, I16_MAX]; omega)).2.2.mp (he2 x hx)

end LibcruxCodeCert.Proofs
