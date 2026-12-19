import LibcruxCodeCert.Spec.Constants

/-!
# Portable Field & Modular Reduction Model (`Arithmetic.lean`)

Tier-2 direct transcription of `libcrux-ml-kem/src/vector/portable/arithmetic.rs`
at pinned commit `ba253df469d83ff57f7bf2b94a17547fbb49f862`.
-/

namespace LibcruxCodeCert.Spec

/-- Structured outcome of `barrett_reduce_element` exposing the `i16` quotient
    and product `quotient * FIELD_MODULUS` to certify absence of signed `i16`
    overflow (`arithmetic.rs:263-303`). -/
structure BarrettTrace where
  t : Int
  quotient : Int
  qProd : Int
  result : Int
  deriving DecidableEq, Repr

/-- Direct transcription of `barrett_reduce_element` (`arithmetic.rs:263-303`). -/
def barrettReduceTrace (value : Int) : BarrettTrace :=
  let t := value * BARRETT_MULTIPLIER + BARRETT_HALF_R
  let quotient := wrapI16 (ashr t BARRETT_SHIFT)
  let qProd := quotient * FIELD_MODULUS
  let result := value - qProd
  { t, quotient, qProd, result }

/-- Scalar result of `barrett_reduce_element`. -/
def barrettReduceElement (value : Int) : Int :=
  (barrettReduceTrace value).result

/-- Structured outcome of `montgomery_reduce_element` exposing intermediate
    `i32` / `i16` terms (`arithmetic.rs:359-466`). -/
structure MontgomeryTrace where
  k : Int
  kLowI16 : Int
  kTimesMod : Int
  c : Int
  valueHigh : Int
  result : Int
  deriving DecidableEq, Repr

/-- Direct transcription of `montgomery_reduce_element` (`arithmetic.rs:359-466`). -/
def montgomeryReduceTrace (value : Int) : MontgomeryTrace :=
  let k := wrapI16 value * Q_INV_MOD_R
  let kLowI16 := wrapI16 k
  let kTimesMod := kLowI16 * FIELD_MODULUS
  let c := wrapI16 (ashr kTimesMod MONTGOMERY_SHIFT)
  let valueHigh := wrapI16 (ashr value MONTGOMERY_SHIFT)
  let result := valueHigh - c
  { k, kLowI16, kTimesMod, c, valueHigh, result }

/-- Scalar result of `montgomery_reduce_element`. -/
def montgomeryReduceElement (value : Int) : Int :=
  (montgomeryReduceTrace value).result

/-- Direct transcription of `montgomery_multiply_fe_by_fer` (`arithmetic.rs:481-490`). -/
def montgomeryMultiplyFeByFer (fe fer : Int) : Int :=
  montgomeryReduceElement (fe * fer)

/-- Direct transcription of `to_unsigned_representative` on a lane (`arithmetic.rs:528-552`).
    `t = a >> 15` (so `t = 0` for `a ≥ 0`, `t = -1` for `a < 0`); `fm = t & 3329`; returns `a + fm`. -/
def toUnsignedRepresentativeElem (a : Int) : Int :=
  let t := ashr a 15
  let fm := if t < 0 then FIELD_MODULUS else 0
  a + fm

/-- Direct transcription of `cond_subtract_3329` on a lane (`arithmetic.rs:219-246`). -/
def condSubtract3329Elem (x : Int) : Int :=
  if x ≥ FIELD_MODULUS then x - FIELD_MODULUS else x

/-- Direct transcription of `get_n_least_significant_bits` (`arithmetic.rs:31-52`). -/
def getNLeastSignificantBits (n : Nat) (value : Nat) : Nat :=
  value % (2 ^ n)

/-- Exact FIPS 203 `to_standard_domain` (`polynomial.rs:490-492`): Montgomery
    multiply by `R^2 mod q = 1353`. -/
def toStandardDomainElem (x : Int) : Int :=
  montgomeryMultiplyFeByFer x MONTGOMERY_R_SQUARED_MOD_Q

end LibcruxCodeCert.Spec
