import LibcruxCodeCert.Spec.SecuritySpec

/-!
# Soundness Proofs for ML-KEM Compression, Decompression & LWE Distortion (`CompressProofs.lean`)

Pure-`Init` Lean 4.37.0 proofs of `S4` (`CompressSound`), `S5` (`DecompressSound`),
tight FIPS 203 Eq. (4.7)–(4.8) roundtrip distortion bounds `≤ ⌈q / 2^{d+1}⌉`,
and the `pqsievecert-frontier` lattice LWE error-norm bridge.
-/

namespace LibcruxCodeCert.Proofs

open LibcruxCodeCert.Spec

/-- Exact characterization of `compress_message_coefficient`: outputs `1` iff
    `833 ≤ fe ≤ 2496`, matching `fipsCompress 1 fe` for every `fe < 3329`. -/
theorem compress_message_coefficient_exact (fe : Nat) (hfe : fe < FIELD_MODULUS_NAT) :
    compressMessageCoefficient fe = (if 833 ≤ fe ∧ fe ≤ 2496 then 1 else 0) ∧
    compressMessageCoefficient fe = fipsCompress 1 fe := by
  simp only [FIELD_MODULUS_NAT] at hfe
  simp only [compressMessageCoefficient, fipsCompress, FIELD_MODULUS_NAT, HALF_MODULUS, ashr]
  have hpow : ((2 ^ 15 : Nat) : Int) = 32768 := by decide
  simp only [hpow]
  split <;> split <;> constructor <;> (try split) <;> omega

/-- Core rational-sandwich proof for constant-time `compress_ciphertext_coefficient`:
    for every `d ∈ {4, 5, 10, 11}` and `fe < 3329`, the hardware-division-free formula
    `((fe * 2^d + 1664) * 10321340) / 2^35` equals the exact quotient
    `(2 * (fe * 2^d) + 3329) / 6658`. -/
theorem compress_ct_quotient_exact (d fe : Nat)
    (hd : ValidCiphertextBits d) (hfe : fe < FIELD_MODULUS_NAT) :
    ((fe * 2 ^ d + 1664) * COMPRESS_MULTIPLIER) / COMPRESS_TWO_POW_35 =
      (2 * (fe * 2 ^ d) + FIELD_MODULUS_NAT) / (2 * FIELD_MODULUS_NAT) := by
  simp only [ValidCiphertextBits, FIELD_MODULUS_NAT, COMPRESS_MULTIPLIER,
    COMPRESS_TWO_POW_35] at hd hfe ⊢
  have hpow : 2 ^ d ≤ 2048 := by
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  have hA : fe * 2 ^ d ≤ 3328 * 2048 := Nat.mul_le_mul (by omega) hpow
  omega

/-- **Headline Theorem 7 (`S4`):** Both `compress_message_coefficient` (`d = 1`) and
    `compress_ciphertext_coefficient` (`d ∈ {4, 5, 10, 11}`) match FIPS 203 Eq. (4.7)
    exactly on all `3329` field elements without hardware division. -/
theorem compress_sound :
    CompressSound compressMessageCoefficient compressCiphertextCoefficient := by
  constructor
  · intro fe hfe
    exact (compress_message_coefficient_exact fe hfe).2
  · intro d fe hd hfe
    simp only [compressCiphertextCoefficient, getNLeastSignificantBits, fipsCompress]
    rw [compress_ct_quotient_exact d fe hd hfe]

/-- **Headline Theorem 8 (`S5`):** `decompress_1` and `decompress_ciphertext_coefficient`
    match FIPS 203 Eq. (4.8) exactly, output strictly `< 3329`, and fit inside `i32`
    throughout intermediate shifts/adds. -/
theorem decompress_sound :
    DecompressSound decompress1Elem decompressCiphertextCoefficientElem := by
  constructor
  · intro b hb
    simp only [decompress1Elem, fipsDecompress, FIELD_MODULUS_NAT]
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with rfl | rfl <;> decide
  · intro d y hd hy
    simp only [ValidCiphertextBits] at hd
    simp only [decompressCiphertextCoefficientElem, fipsDecompress, FIELD_MODULUS_NAT]
    constructor
    · congr 1; omega
    · rcases hd with rfl | rfl | rfl | rfl <;> omega

/-- **Headline Theorem 9 (`Compress_1 ∘ Decompress_1 = id` & Tight FIPS 203 Distortion Bound):**
    (1) Message bit roundtrip `compress_1(decompress_1(b)) = b` is exact;
    (2) For all `d ∈ {1, 4, 5, 10, 11}` and `x < 3329`, the cyclic compression error satisfies
        `modDistQ (Decompress_d (Compress_d x)) x ≤ ⌈3329 / 2^{d+1}⌉`,
        and `Decompress_d` intermediate `2 * y * 3329 + 2^d` stays `< 2^{31}` (`fitsI32`). -/
theorem compress_decompress_roundtrip_and_distortion :
    (∀ b : Nat, b < 2 → compressMessageCoefficient (decompress1Elem b) = b) ∧
    (∀ d x : Nat, (d = 1 ∨ ValidCiphertextBits d) → x < FIELD_MODULUS_NAT →
      modDistQ (fipsDecompress d (fipsCompress d x)) x ≤ fipsCompressionErrorBound d) ∧
    (∀ d y : Nat, ValidCiphertextBits d → y < 2 ^ d →
      fitsI32 ((2 * y * FIELD_MODULUS_NAT + 2 ^ d : Nat) : Int)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with rfl | rfl
    · have h := (compress_message_coefficient_exact 0 (by unfold FIELD_MODULUS_NAT; omega)).1
      simpa [decompress1Elem] using h
    · have h := (compress_message_coefficient_exact 1665 (by unfold FIELD_MODULUS_NAT; omega)).1
      simpa [decompress1Elem] using h
  · intro d x hd hx
    simp only [ValidCiphertextBits, FIELD_MODULUS_NAT] at hd hx
    have hdist_helper : ∀ (y bound : Nat), y < 3329 →
        ((y ≥ x ∧ y - x ≤ bound) ∨ (x ≥ y ∧ x - y ≤ bound) ∨ (y = 0 ∧ 3329 - x ≤ bound)) →
        modDistQ y x ≤ bound := by
      intro y bound hy hcases
      simp only [modDistQ, FIELD_MODULUS_NAT]
      have hxmod : x % 3329 = x := Nat.mod_eq_of_lt hx
      have hymod : y % 3329 = y := Nat.mod_eq_of_lt hy
      rw [hxmod, hymod]
      rcases hcases with ⟨hge, hle⟩ | ⟨hge, hle⟩ | ⟨rfl, hle⟩
      · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
      · exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
      · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    have hcase : ∀ (d : Nat), (d = 1 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11) →
        modDistQ (fipsDecompress d (fipsCompress d x)) x ≤ fipsCompressionErrorBound d := by
      intro d hd'
      apply hdist_helper _ _ (by
        simp only [fipsDecompress, fipsCompress, FIELD_MODULUS_NAT]
        rcases hd' with rfl | rfl | rfl | rfl | rfl <;> omega)
      simp only [fipsDecompress, fipsCompress, fipsCompressionErrorBound, FIELD_MODULUS_NAT]
      by_cases hk : (2 * (x * 2 ^ d) + 3329) / (2 * 3329) < 2 ^ d
      · rw [Nat.mod_eq_of_lt hk]
        by_cases hge : (2 * ((2 * (x * 2 ^ d) + 3329) / (2 * 3329)) * 3329 + 2 ^ d) / 2 ^ (d + 1) ≥ x
        · exact Or.inl ⟨hge, by rcases hd' with rfl | rfl | rfl | rfl | rfl <;> omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by rcases hd' with rfl | rfl | rfl | rfl | rfl <;> omega⟩)
      · have hkeq : (2 * (x * 2 ^ d) + 3329) / (2 * 3329) = 2 ^ d := by
          rcases hd' with rfl | rfl | rfl | rfl | rfl <;> omega
        rw [hkeq, Nat.mod_self]
        exact Or.inr (Or.inr ⟨by rcases hd' with rfl | rfl | rfl | rfl | rfl <;> omega,
                              by rcases hd' with rfl | rfl | rfl | rfl | rfl <;> omega⟩)
    exact hcase d hd
  · intro d y hd hy
    simp only [ValidCiphertextBits] at hd
    simp only [fitsI32, I32_MIN, I32_MAX, FIELD_MODULUS_NAT]
    rcases hd with rfl | rfl | rfl | rfl <;> omega

/-- **Headline Theorem 10 (`pqsievecert-frontier` Lattice LWE Noise Bridge):**
    Bridges ML-KEM's concrete FIPS 203 `d_u ∈ {10, 11}` / `d_v ∈ {4, 5}` ciphertext
    compression error radii to exact `ℓ_∞` rounding-noise bounds (`2`, `1`, `105`, `53`),
    ensuring total single-coefficient rounding distortion stays strictly below `q / 4 = 832`
    (the FIPS 203 decryption threshold `833 ≤ fe ≤ 2496` for message bit `1`). -/
theorem pqsieve_mlkem_lwe_norm_bridge :
    fipsCompressionErrorBound 10 = 2 ∧
    fipsCompressionErrorBound 11 = 1 ∧
    fipsCompressionErrorBound 4 = 105 ∧
    fipsCompressionErrorBound 5 = 53 ∧
    (∀ x : Nat, x < FIELD_MODULUS_NAT →
      modDistQ (fipsDecompress 4 (fipsCompress 4 x)) x +
      modDistQ (fipsDecompress 10 (fipsCompress 10 x)) x < 832) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro x hx
  have h4 := compress_decompress_roundtrip_and_distortion.2.1 4 x (Or.inr (Or.inl rfl)) hx
  have h10 := compress_decompress_roundtrip_and_distortion.2.1 10 x
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hx
  have hb4 : fipsCompressionErrorBound 4 = 105 := by decide
  have hb10 : fipsCompressionErrorBound 10 = 2 := by decide
  omega

end LibcruxCodeCert.Proofs
