import LibcruxCodeCert.Spec.SecuritySpec

namespace BugInjection.Mutants.ValidatePkSkipCondSub

open LibcruxCodeCert.Spec

/-- Mutant of `condSubtract3329Elem` acting as the identity (`serialize.rs:138`). -/
def condSubIdentity (x : Int) : Int := x

/-- Mutant of `validatePkTriple` skipping conditional subtraction by `q = 3329`. -/
def validatePkMutant (b0 b1 b2 : Nat) : Bool :=
  let (c0, c1) := deserialize12Pair b0 b1 b2
  let (o0, o1, o2) := serialize12Pair c0 c1
  (o0 == b0) && (o1 == b1) && (o2 == b2)

end BugInjection.Mutants.ValidatePkSkipCondSub
