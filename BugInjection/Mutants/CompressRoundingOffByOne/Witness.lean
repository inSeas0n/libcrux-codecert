import LibcruxCodeCert.Spec.SecuritySpec

namespace BugInjection.Mutants.CompressRoundingOffByOne

open LibcruxCodeCert.Spec

/-- Mutant of `compressCiphertextCoefficient` replacing `+ 1664` (`⌊q/2⌋`) with
    `+ 1665` (`⌈q/2⌉`) at `compress.rs:124`. -/
def compressCtMutant (d fe : Nat) : Nat :=
  let shifted := fe * (2 ^ d)
  let biased := shifted + 1665
  let scaled := biased * COMPRESS_MULTIPLIER
  let quot := scaled / COMPRESS_TWO_POW_35
  getNLeastSignificantBits d quot

def witnessD : Nat := 4
def witnessFe : Nat := 104

end BugInjection.Mutants.CompressRoundingOffByOne
