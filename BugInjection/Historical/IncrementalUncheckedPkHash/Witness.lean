import LibcruxCodeCert.Spec.SecuritySpec

namespace BugInjection.Historical.IncrementalUncheckedPkHash

open LibcruxCodeCert.Spec

/-- Mutant of `validateIncrementalKeyPair` reverting commit `76d020612c`'s
    public-key hash consistency check (`types.rs:607-609`). -/
def mutantValidateKp (kp : IncrementalKeyPairInput) : Bool :=
  let pk2Ok := kp.pk2Triples.all (fun (b0, b1, b2) => coefficientsBelowQTriple b0 b1 b2)
  let skOk := i16sInRangeList kp.skCoeffs (-FIELD_MAX) FIELD_MAX
  let matOk := i16sInRangeList kp.matrixCoeffs 0 FIELD_MAX
  pk2Ok && skOk && matOk

def witnessKp : IncrementalKeyPairInput :=
  { pk2Triples := [(0, 0, 0)]
    skCoeffs := [0]
    matrixCoeffs := [0]
    computedPkHash := [1]
    storedPkHash := [2] }

end BugInjection.Historical.IncrementalUncheckedPkHash
