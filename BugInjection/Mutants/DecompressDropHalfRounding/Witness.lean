import LibcruxCodeCert.Spec.SecuritySpec

namespace BugInjection.Mutants.DecompressDropHalfRounding

open LibcruxCodeCert.Spec

/-- Mutant of `decompressCiphertextCoefficientElem` dropping `+ (2 ^ d)`
    (`compress.rs:349`). -/
def decompressCtMutant (d y : Nat) : Nat :=
  (y * FIELD_MODULUS_NAT * 2) / (2 ^ (d + 1))

def witnessD : Nat := 4
def witnessY : Nat := 8

end BugInjection.Mutants.DecompressDropHalfRounding
