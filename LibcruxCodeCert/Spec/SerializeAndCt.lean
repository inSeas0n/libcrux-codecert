import LibcruxCodeCert.Spec.Constants
import LibcruxCodeCert.Spec.Arithmetic

/-!
# ML-KEM Serialization, Rejection Sampling, Constant-Time FO & Incremental Guards (`SerializeAndCt.lean`)

Tier-2 direct transcription of:
- `libcrux-ml-kem/src/vector/portable/serialize.rs` (`serialize_12_int`, `deserialize_12_int`)
- `libcrux-ml-kem/src/vector/portable/sampling.rs` (`rej_sample`)
- `libcrux-ml-kem/src/constant_time_ops.rs` (`inz`, `compare`, `select_ct`,
  `compare_ciphertexts_select_shared_secret_in_constant_time`)
- `libcrux-ml-kem/src/ind_cca.rs` (`validate_public_key`)
- `libcrux-ml-kem/src/ind_cca/incremental/types.rs` (`i16s_in_range`,
  `coefficients_below_q`, `KeyPair::from_bytes` validation)
-/

namespace LibcruxCodeCert.Spec

/-- Direct transcription of `serialize_12_int` (`vector/portable/serialize.rs:598-603`)
    on a pair of 12-bit non-negative integers `(v0, v1) ∈ [0, 4095]^2` -> 3 bytes. -/
def serialize12Pair (v0 v1 : Nat) : Nat × Nat × Nat :=
  let r0 := v0 % 256
  let r1 := ((v0 / 256) % 16) + ((v1 % 16) * 16)
  let r2 := (v1 / 16) % 256
  (r0, r1, r2)

/-- Direct transcription of `deserialize_12_int` (`vector/portable/serialize.rs:665-672`)
    on 3 bytes `(b0, b1, b2) ∈ [0, 255]^3` -> pair of 12-bit integers `(r0, r1)`. -/
def deserialize12Pair (b0 b1 b2 : Nat) : Nat × Nat :=
  let r0 := ((b1 % 16) * 256) + (b0 % 256)
  let r1 := ((b2 % 256) * 16) + ((b1 / 16) % 16)
  (r0, r1)

/-- FIPS 203 Section 7.2 modulus check on a 3-byte chunk as implemented in
    `ind_cca.rs:137-153` (`validate_public_key` via `deserialize_12` ->
    `cond_subtract_3329` -> `serialize_12` == original bytes). -/
def validatePkTriple (b0 b1 b2 : Nat) : Bool :=
  let (c0, c1) := deserialize12Pair b0 b1 b2
  let r0 := if c0 ≥ FIELD_MODULUS_NAT then c0 - FIELD_MODULUS_NAT else c0
  let r1 := if c1 ≥ FIELD_MODULUS_NAT then c1 - FIELD_MODULUS_NAT else c1
  let (o0, o1, o2) := serialize12Pair r0 r1
  (o0 == b0) && (o1 == b1) && (o2 == b2)

/-- Direct transcription of `coefficients_below_q` on a 3-byte chunk
    (`ind_cca/incremental/types.rs:84-92`). -/
def coefficientsBelowQTriple (b0 b1 b2 : Nat) : Bool :=
  let (c0, c1) := deserialize12Pair b0 b1 b2
  (c0 < FIELD_MODULUS_NAT) && (c1 < FIELD_MODULUS_NAT)

/-- Direct transcription of one 3-byte iteration of `rej_sample`
    (`vector/portable/sampling.rs:8-33`), appending accepted samples `< 3329`
    up to the vector capacity `16`. -/
def rejSampleTriple (b0 b1 b2 : Nat) (acc : List Nat) : List Nat :=
  let (d1, d2) := deserialize12Pair b0 b1 b2
  let acc1 := if d1 < FIELD_MODULUS_NAT ∧ acc.length < 16 then acc ++ [d1] else acc
  if d2 < FIELD_MODULUS_NAT ∧ acc1.length < 16 then acc1 ++ [d2] else acc1

/-- Direct transcription of `inz` (`constant_time_ops.rs:53-67`):
    `let v = value as u16; (((!v).wrapping_add(1) >> 8) as u8) & 1`. -/
def ctInzU8 (v : UInt8) : UInt8 :=
  let v16 : UInt16 := v.toUInt16
  let res16 : UInt16 := (~~~v16 + 1) >>> 8
  res16.toUInt8 &&& 1

/-- Accumulator fold of `compare` (`constant_time_ops.rs:82-133`):
    `r := r | (lhs[i] ^ rhs[i])`. -/
def ctCompareAcc : List UInt8 → List UInt8 → UInt8 → UInt8
  | a :: as, b :: bs, r => ctCompareAcc as bs (r ||| (a ^^^ b))
  | _, _, r => r

/-- Direct transcription of `compare_ciphertexts_in_constant_time`
    (`constant_time_ops.rs:82-144`). -/
def ctCompareCiphertexts (lhs rhs : List UInt8) : UInt8 :=
  ctInzU8 (ctCompareAcc lhs rhs 0)

/-- Branchless byte-level mask selection (`constant_time_ops.rs:155-216`):
    `mask = is_non_zero(selector).wrapping_sub(1)`;
    `out[i] = (lhs[i] & mask) | (rhs[i] & !mask)`. -/
def ctSelectByte (a b selector : UInt8) : UInt8 :=
  let mask : UInt8 := ctInzU8 selector - 1
  (a &&& mask) ||| (b &&& (~~~mask))

/-- Direct transcription of `select_ct` on equal-length byte lists
    (`constant_time_ops.rs:155-216`). -/
def ctSelectBytes (lhs rhs : List UInt8) (selector : UInt8) : List UInt8 :=
  List.zipWith (fun a b => ctSelectByte a b selector) lhs rhs

/-- Direct transcription of `compare_ciphertexts_select_shared_secret_in_constant_time`
    (`constant_time_ops.rs:243-258`). -/
def ctCompareSelect (lhsC rhsC lhsS rhsS : List UInt8) : List UInt8 :=
  let selector := ctCompareCiphertexts lhsC rhsC
  ctSelectBytes lhsS rhsS selector

/-- Direct transcription of one `i16` check in `i16s_in_range`
    (`ind_cca/incremental/types.rs:68-77`):
    widens `x, min, max` to `i32` (`Int`), computes `(x - min) | (max - x)` sign bit
    (negative iff `x - min < 0 ∨ max - x < 0`). -/
def i16InRangeSignBit (x lo hi : Int) : Bool :=
  let d1 : Int := x - lo
  let d2 : Int := hi - x
  !(d1 < 0 ∨ d2 < 0)

/-- Direct transcription of `i16s_in_range` over a list of `i16` values
    (`ind_cca/incremental/types.rs:68-77`). -/
def i16sInRangeList (xs : List Int) (lo hi : Int) : Bool :=
  xs.all (fun x => i16InRangeSignBit x lo hi)

/-- Abstracted input record for `incremental::types::KeyPair::from_bytes`
    (`ind_cca/incremental/types.rs:577-636`) capturing all 4 security guards:
    `pk2` canonical 12-bit coefficients `< q`, `sk` in `[-3328, 3328]`,
    `matrix` in `[0, 3328]`, and `H(pk2 || seed) == pk1.hash`. -/
structure IncrementalKeyPairInput where
  pk2Triples : List (Nat × Nat × Nat)
  skCoeffs : List Int
  matrixCoeffs : List Int
  computedPkHash : List UInt8
  storedPkHash : List UInt8
  deriving DecidableEq, Repr

/-- Direct transcription of the validation guards in `KeyPair::from_bytes`
    (`ind_cca/incremental/types.rs:589-609`, hardened by commits `ed223354be` & `76d020612c`). -/
def validateIncrementalKeyPair (kp : IncrementalKeyPairInput) : Bool :=
  let pk2Ok := kp.pk2Triples.all (fun (b0, b1, b2) => coefficientsBelowQTriple b0 b1 b2)
  let skOk := i16sInRangeList kp.skCoeffs (-FIELD_MAX) FIELD_MAX
  let matOk := i16sInRangeList kp.matrixCoeffs 0 FIELD_MAX
  let hashOk := kp.computedPkHash == kp.storedPkHash
  pk2Ok && skOk && matOk && hashOk

/-- Direct transcription of the validation guards in `EncapsState::try_from_bytes`
    (`ind_cca/incremental/types.rs:330-344`, hardened by commit `ed223354be`). -/
def validateEncapsState (rAsNtt error2 : List Int) : Bool :=
  let rOk := i16sInRangeList rAsNtt (-FIELD_MAX) FIELD_MAX
  let e2Ok := i16sInRangeList error2 (-2) 2
  rOk && e2Ok

end LibcruxCodeCert.Spec
