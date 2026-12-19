import LibcruxCodeCert.Spec.Constants
import LibcruxCodeCert.Spec.Arithmetic

/-!
# ML-KEM Compression & Decompression Model (`Compress.lean`)

Tier-2 direct transcription of `libcrux-ml-kem/src/vector/portable/compress.rs`
at pinned commit `ba253df469d83ff57f7bf2b94a17547fbb49f862`, together with the
exact FIPS 203 Section 4.2.1 `Compress_d` and `Decompress_d` definitions.
-/

namespace LibcruxCodeCert.Spec

/-- Exact NIST FIPS 203 Eq. (4.7) `Compress_d(x) = ⌊(2^d / q) · x + 1/2⌋ mod 2^d`
    written in exact integer arithmetic as `((2 * (x * 2^d) + q) / (2 * q)) % 2^d`. -/
def fipsCompress (d fe : Nat) : Nat :=
  ((2 * (fe * 2 ^ d) + FIELD_MODULUS_NAT) / (2 * FIELD_MODULUS_NAT)) % (2 ^ d)

/-- Exact NIST FIPS 203 Eq. (4.8) `Decompress_d(y) = ⌊(q / 2^d) · y + 1/2⌋`
    written in exact integer arithmetic as `(2 * y * q + 2^d) / 2^{d+1}`. -/
def fipsDecompress (d y : Nat) : Nat :=
  (2 * y * FIELD_MODULUS_NAT + 2 ^ d) / (2 ^ (d + 1))

/-- Direct transcription of `compress_message_coefficient` (`compress.rs:31-98`).
    Uses signed 16-bit branchless arithmetic shift and XOR abs trick:
    `shifted = 1664 - fe`, `mask = shifted >> 15`,
    `shifted_to_positive = if shifted < 0 then -shifted - 1 else shifted`,
    `shifted_positive_in_range = shifted_to_positive - 832`,
    output bit is 1 iff `shifted_positive_in_range < 0`. -/
def compressMessageCoefficient (fe : Nat) : Nat :=
  let shifted : Int := HALF_MODULUS - (fe : Int)
  let mask : Int := ashr shifted 15
  let shiftedToPositive : Int := if mask < 0 then -shifted - 1 else shifted
  let shiftedPositiveInRange : Int := shiftedToPositive - 832
  let r0 : Int := ashr shiftedPositiveInRange 15
  if r0 < 0 then 1 else 0

/-- Direct transcription of `compress_ciphertext_coefficient` (`compress.rs:112-130`).
    Constant-time Barrett-like reciprocal multiplication by `10_321_340` and shift `>> 35`
    avoiding variable-time hardware division (KyberSlash defense). -/
def compressCiphertextCoefficient (d fe : Nat) : Nat :=
  let shifted := fe * (2 ^ d)
  let biased := shifted + 1664
  let scaled := biased * COMPRESS_MULTIPLIER
  let quot := scaled / COMPRESS_TWO_POW_35
  getNLeastSignificantBits d quot

/-- Direct transcription of `decompress_1` on a single bit (`compress.rs:257-291`):
    `s = 0 - a`, `res = s & 1665` (maps `0 -> 0`, `1 -> 1665`). -/
def decompress1Elem (bit : Nat) : Nat :=
  if bit == 0 then 0 else 1665

/-- Direct transcription of `decompress_ciphertext_coefficient` on a lane
    (`compress.rs:304-370`): `((y * 3329) << 1 + (1 << d)) >> (d + 1)`. -/
def decompressCiphertextCoefficientElem (d y : Nat) : Nat :=
  let prod := y * FIELD_MODULUS_NAT
  let shifted := prod * 2 + (2 ^ d)
  shifted / (2 ^ (d + 1))

/-- Modular cyclic distance `min((a - b) mod q, (b - a) mod q)` in `ℤ_q`. -/
def modDistQ (a b : Nat) : Nat :=
  let d1 := (a + FIELD_MODULUS_NAT - (b % FIELD_MODULUS_NAT)) % FIELD_MODULUS_NAT
  let d2 := (b + FIELD_MODULUS_NAT - (a % FIELD_MODULUS_NAT)) % FIELD_MODULUS_NAT
  min d1 d2

/-- Exact FIPS 203 ceiling noise radius `⌈q / 2^{d+1}⌉`. -/
def fipsCompressionErrorBound (d : Nat) : Nat :=
  (FIELD_MODULUS_NAT + 2 ^ (d + 1) - 1) / (2 ^ (d + 1))

end LibcruxCodeCert.Spec
