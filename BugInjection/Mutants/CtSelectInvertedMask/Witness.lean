import LibcruxCodeCert.Spec.SecuritySpec

namespace BugInjection.Mutants.CtSelectInvertedMask

open LibcruxCodeCert.Spec

/-- Mutant of `ctSelectByte` swapping `mask` and `~~~mask` (`constant_time_ops.rs:176`). -/
def ctSelectByteMutant (a b selector : UInt8) : UInt8 :=
  let mask : UInt8 := ctInzU8 selector - 1
  (a &&& (~~~mask)) ||| (b &&& mask)

def ctCompareSelectMutant (lhsC rhsC lhsS rhsS : List UInt8) : List UInt8 :=
  let selector := ctCompareCiphertexts lhsC rhsC
  List.zipWith (fun a b => ctSelectByteMutant a b selector) lhsS rhsS

def witnessC : List UInt8 := [7]
def witnessLhsS : List UInt8 := [170]
def witnessRhsS : List UInt8 := [85]

end BugInjection.Mutants.CtSelectInvertedMask
