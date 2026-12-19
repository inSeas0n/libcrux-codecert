import LibcruxCodeCert.Spec.SecuritySpec

namespace BugInjection.Historical.IncrementalStateOutOfRange

open LibcruxCodeCert.Spec

/-- Mutant of `validateEncapsState` reverting commit `ed223354be`'s
    `i16s_in_range` bounds checks on `r_as_ntt` and `error2` (`types.rs:339-343`). -/
def mutantValidateState (_rAsNtt _error2 : List Int) : Bool := true

def witnessR : List Int := [32767]
def witnessE2 : List Int := [0]

end BugInjection.Historical.IncrementalStateOutOfRange
