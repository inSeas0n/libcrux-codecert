import LibcruxCodeCert.Spec.SecuritySpec

namespace BugInjection.Mutants.MontgomeryNegatedQInv

open LibcruxCodeCert.Spec

/-- Mutant of `montgomeryReduceElement` using `3327` (`-q^{-1} mod 2^16`) instead of
    `Q_INV_MOD_R = 62209` (`arithmetic.rs:366`). -/
def montgomeryMutantElement (value : Int) : Int :=
  let k := wrapI16 value * 3327
  let kLowI16 := wrapI16 k
  let kTimesMod := kLowI16 * FIELD_MODULUS
  let c := wrapI16 (ashr kTimesMod MONTGOMERY_SHIFT)
  let valueHigh := wrapI16 (ashr value MONTGOMERY_SHIFT)
  valueHigh - c

/-- Forward NTT butterfly calling the mutated Montgomery reduction. -/
def nttButterflyMutant (a b zeta : Int) : Int × Int :=
  let t := montgomeryMutantElement (b * zeta)
  (a + t, a - t)

def witnessV : Int := 1

end BugInjection.Mutants.MontgomeryNegatedQInv
