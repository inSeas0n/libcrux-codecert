import LibcruxCodeCert.Spec.Constants
import LibcruxCodeCert.Spec.Arithmetic

/-!
# ML-KEM NTT Butterfly, Layer Bounds & Basecase Multiplication Model (`Ntt.lean`)

Tier-2 direct transcription of `libcrux-ml-kem/src/vector/portable/ntt.rs`,
`src/ntt.rs`, and `src/invert_ntt.rs` at pinned commit
`ba253df469d83ff57f7bf2b94a17547fbb49f862`.
-/

namespace LibcruxCodeCert.Spec

/-- Direct transcription of portable forward Cooley-Tukey butterfly `ntt_step`
    (`vector/portable/ntt.rs:19-64`). -/
def nttButterfly (a b zeta : Int) : Int × Int :=
  let t := montgomeryMultiplyFeByFer b zeta
  (a + t, a - t)

/-- Direct transcription of portable inverse Gentleman-Sande butterfly `inv_ntt_step`
    (`vector/portable/ntt.rs:135-170`). -/
def invNttButterfly (a b zeta : Int) : Int × Int :=
  let aMinusB := b - a
  let aPlusB := b + a
  let o0 := barrettReduceElement aPlusB
  let o1 := montgomeryMultiplyFeByFer aMinusB zeta
  (o0, o1)

/-- Structured trace for `ntt_multiply_binomials` exposing all `i32` intermediates
    to certify zero signed 32-bit overflow (`vector/portable/ntt.rs:311-438`). -/
structure BinomialMulTrace where
  a0b0 : Int
  a1b1 : Int
  a1b1Mont : Int
  a1b1Zeta : Int
  sum0 : Int
  c0 : Int
  a0b1 : Int
  a1b0 : Int
  sum1 : Int
  c1 : Int
  deriving DecidableEq, Repr

/-- Direct transcription of `ntt_multiply_binomials` (`vector/portable/ntt.rs:311-438`). -/
def nttMultiplyBinomialsTrace (a0 a1 b0 b1 zeta : Int) : BinomialMulTrace :=
  let a0b0 := a0 * b0
  let a1b1 := a1 * b1
  let a1b1Mont := montgomeryReduceElement a1b1
  let a1b1Zeta := a1b1Mont * zeta
  let sum0 := a0b0 + a1b1Zeta
  let c0 := montgomeryReduceElement sum0
  let a0b1 := a0 * b1
  let a1b0 := a1 * b0
  let sum1 := a0b1 + a1b0
  let c1 := montgomeryReduceElement sum1
  { a0b0, a1b1, a1b1Mont, a1b1Zeta, sum0, c0, a0b1, a1b0, sum1, c1 }

/-- Scalar output pair `(c0, c1)` of `ntt_multiply_binomials`. -/
def nttMultiplyBinomials (a0 a1 b0 b1 zeta : Int) : Int × Int :=
  let tr := nttMultiplyBinomialsTrace a0 a1 b0 b1 zeta
  (tr.c0, tr.c1)

/-- Forward NTT layer-7 unreduced butterfly for small binomially sampled inputs
    (`ntt.rs:300-319`, multiplying by `-1600` directly without Montgomery reduction). -/
def nttLayer7Unreduced (a b : Int) : Int × Int :=
  let t := b * (-1600)
  (a + t, a - t)

/-- Forward NTT bound propagation across `k` Montgomery-butterfly layers starting from bound `B`. -/
def forwardNttBound (B : Int) (layers : Nat) : Int :=
  B + (layers : Int) * FIELD_MAX

/-- Inverse NTT `invert_ntt_montgomery` input bound for rank `K ∈ {2, 3, 4}`
    after accumulating `K` `ntt_multiply` outputs (`|c| ≤ K * 3328 ≤ 4 * 3328`). -/
def invNttInputBound (k : Nat) : Int :=
  (k : Int) * FIELD_MAX

/-- Post-`invert_ntt_montgomery` normalization in `polynomial.rs:281-312` (`subtract_reduce`),
    `polynomial.rs:361-407` (`add_message_error_reduce`), and `polynomial.rs:442-472`
    (`add_error_reduce`): Montgomery-multiply by `1441` (`128^{-1} * R^2 mod q`). -/
def invNttRescaleElem (x : Int) : Int :=
  montgomeryMultiplyFeByFer x INV_NTT_MONT_FACTOR

end LibcruxCodeCert.Spec
