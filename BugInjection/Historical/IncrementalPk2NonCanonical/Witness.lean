import LibcruxCodeCert.Spec.SecuritySpec

namespace BugInjection.Historical.IncrementalPk2NonCanonical

open LibcruxCodeCert.Spec

/-- Mutant of `validateIncrementalKeyPair` reverting commit `ed223354be`'s
    `coefficients_below_q` check on `PublicKey2::try_from` (`types.rs:420-422`). -/
def mutantValidateKp (kp : IncrementalKeyPairInput) : Bool :=
  let skOk := i16sInRangeList kp.skCoeffs (-FIELD_MAX) FIELD_MAX
  let matOk := i16sInRangeList kp.matrixCoeffs 0 FIELD_MAX
  let hashOk := kp.computedPkHash == kp.storedPkHash
  skOk && matOk && hashOk

/-- Concrete 3-byte `ByteEncode_12` triple encoding `(c0 = 3329, c1 = 0)`:
    `b0 = 0x01, b1 = 0x0d, b2 = 0x00` (`(0x0d % 16) * 256 + 1 = 3329`). -/
def witnessKp : IncrementalKeyPairInput :=
  { pk2Triples := [(1, 13, 0)]
    skCoeffs := [0]
    matrixCoeffs := [0]
    computedPkHash := [1]
    storedPkHash := [1] }

end BugInjection.Historical.IncrementalPk2NonCanonical
