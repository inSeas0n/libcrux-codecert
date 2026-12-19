/-!
# ML-KEM Constants & Exact Fixed-Width Arithmetic Primitives (`Constants.lean`)

Tier-2 operational model constants transcribed from `cryspen/libcrux`
(`libcrux-ml-kem/src/vector/traits.rs`, `src/constants.rs`,
`src/vector/portable/arithmetic.rs`, `src/polynomial.rs`) at pinned commit
`ba253df469d83ff57f7bf2b94a17547fbb49f862` (`v0.0.13`).
-/

namespace LibcruxCodeCert.Spec

/-- ML-KEM prime field modulus `q = 3329` (`traits.rs:2`). -/
def FIELD_MODULUS : Int := 3329

/-- Natural-number form of `FIELD_MODULUS`. -/
def FIELD_MODULUS_NAT : Nat := 3329

/-- Maximum unsigned field representative `q - 1 = 3328`. -/
def FIELD_MAX : Int := 3328

/-- Half modulus `⌊q / 2⌋ = 1664`. -/
def HALF_MODULUS : Int := 1664

/-- Rounded half modulus `⌈q / 2⌉ = 1665`. -/
def HALF_MODULUS_CEIL : Int := 1665

/-- Ring dimension `n = 256` (`constants.rs:5`). -/
def COEFFICIENTS_IN_RING_ELEMENT : Nat := 256

/-- Shared secret size in bytes (`constants.rs:14`). -/
def SHARED_SECRET_SIZE : Nat := 32

/-- Montgomery shift `16` and radix `R = 2^16 = 65536` (`arithmetic.rs:19-22`). -/
def MONTGOMERY_SHIFT : Nat := 16
def MONTGOMERY_R : Int := 65536

/-- `q^{-1} mod 2^16 = 62209` (`traits.rs:4`; note `62209 * 3329 ≡ 1 (mod 65536)`). -/
def Q_INV_MOD_R : Int := 62209

/-- `R^{-1} mod 3329 = 169` (`65536 * 169 ≡ 1 (mod 3329)`). -/
def MONT_R_INV_MOD_Q : Int := 169

/-- `R^2 mod 3329 = 1353` (`traits.rs:1`). -/
def MONTGOMERY_R_SQUARED_MOD_Q : Int := 1353

/-- Inverse-NTT final scaling factor `f = 128^{-1} * R^2 mod q = 1441` (`polynomial.rs:282`). -/
def INV_NTT_MONT_FACTOR : Int := 1441

/-- Barrett reduction constants (`traits.rs:5-6`, `arithmetic.rs:25`). -/
def BARRETT_SHIFT : Nat := 26
def BARRETT_R : Int := 67108864
def BARRETT_HALF_R : Int := 33554432
def BARRETT_MULTIPLIER : Int := 20159
def BARRETT_INPUT_BOUND : Int := 28296

/-- Exact constant-time ciphertext compression multiplier (`compress.rs:126-127`). -/
def COMPRESS_MULTIPLIER : Nat := 10321340
def COMPRESS_SHIFT : Nat := 35
def COMPRESS_TWO_POW_35 : Nat := 34359738368

/-- Signed 16-bit and 32-bit range limits. -/
def I16_MIN : Int := -32768
def I16_MAX : Int := 32767
def I32_MIN : Int := -2147483648
def I32_MAX : Int := 2147483647

/-- Predicate asserting `|x| ≤ b` (mirrors `Spec.Utils.is_i16b` / `is_intb`). -/
def absLe (x b : Int) : Prop := -b ≤ x ∧ x ≤ b

/-- Predicate asserting `x` fits in signed 16-bit two's complement. -/
def fitsI16 (x : Int) : Prop := I16_MIN ≤ x ∧ x ≤ I16_MAX

/-- Predicate asserting `x` fits in signed 32-bit two's complement. -/
def fitsI32 (x : Int) : Prop := I32_MIN ≤ x ∧ x ≤ I32_MAX

/-- Exact two's-complement wrap to `i16` (`value as i16` in Rust). -/
def wrapI16 (x : Int) : Int :=
  let r := x % 65536
  if r < 32768 then r else r - 65536

/-- Exact two's-complement arithmetic right shift by `s` (`x >> s` for signed Rust ints).
    In Lean 4 `Int`, Euclidean division `x / (2 ^ s : Int)` equals floor division for `2^s > 0`. -/
def ashr (x : Int) (s : Nat) : Int :=
  x / ((2 ^ s : Nat) : Int)

/-- Supported ciphertext compression bit-widths `d ∈ {4, 5, 10, 11}` (FIPS 203 Table 2). -/
def ValidCiphertextBits (d : Nat) : Prop :=
  d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11

/-- All 128 precomputed NTT twiddle factors `ZETAS_TIMES_MONTGOMERY_R` (`polynomial.rs:3-17`). -/
def ZETAS_TIMES_MONTGOMERY_R : List Int :=
  [ -1044, -758, -359, -1517, 1493, 1422, 287, 202, -171, 622, 1577, 182, 962, -1202, -1474,
    1468, 573, -1325, 264, 383, -829, 1458, -1602, -130, -681, 1017, 732, 608, -1542, 411,
    -205, -1571, 1223, 652, -552, 1015, -1293, 1491, -282, -1544, 516, -8, -320, -666, -1618,
    -1162, 126, 1469, -853, -90, -271, 830, 107, -1421, -247, -951, -398, 961, -1508, -725,
    448, -1065, 677, -1275, -1103, 430, 555, 843, -1251, 871, 1550, 105, 422, 587, 177, -235,
    -291, -460, 1574, 1653, -246, 778, 1159, -147, -777, 1483, -602, 1119, -1590, 644, -872,
    349, 418, 329, -156, -75, 817, 1097, 603, 610, 1322, -1285, -1465, 384, -1215, -136, 1218,
    -1335, -874, 220, -1187, -1659, -1185, -1530, -1278, 794, -1510, -854, -870, 478, -108,
    -308, 996, 991, 958, -1460, 1522, 1628 ]

/-- 7-bit bit-reversal `BitRev_7(i)` (FIPS 203 Algorithm 9/10). -/
def bitRev7 (i : Nat) : Nat :=
  let b0 := (i >>> 0) &&& 1
  let b1 := (i >>> 1) &&& 1
  let b2 := (i >>> 2) &&& 1
  let b3 := (i >>> 3) &&& 1
  let b4 := (i >>> 4) &&& 1
  let b5 := (i >>> 5) &&& 1
  let b6 := (i >>> 6) &&& 1
  (b0 <<< 6) ||| (b1 <<< 5) ||| (b2 <<< 4) ||| (b3 <<< 3) ||| (b4 <<< 2) ||| (b5 <<< 1) ||| b6

/-- Modular exponentiation `a^e mod q` in `Nat`. -/
def modPow (a e q : Nat) : Nat :=
  match e with
  | 0 => 1 % q
  | e' + 1 => (a * modPow a e' q) % q

/-- Centered modular representative in `[-1664, 1664]` for `x ∈ [0, 3328]`. -/
def centerModQ (x : Nat) : Int :=
  let r := x % FIELD_MODULUS_NAT
  if r ≤ 1664 then (r : Int) else (r : Int) - FIELD_MODULUS

/-- Expected `i`-th entry of `ZETAS_TIMES_MONTGOMERY_R`: `17^{BitRev_7(i)} * R mod^{±} q`
    (with `i = 0` set to `17^0 * R = 65536 ≡ -1044 mod q`). -/
def expectedZetaMont (i : Nat) : Int :=
  centerModQ ((modPow 17 (bitRev7 i) FIELD_MODULUS_NAT * 65536) % FIELD_MODULUS_NAT)

end LibcruxCodeCert.Spec
