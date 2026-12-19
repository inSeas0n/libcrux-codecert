import LibcruxCodeCert.Spec.SecuritySpec

namespace BugInjection.Mutants.BarrettRoundingBiasDrop

open LibcruxCodeCert.Spec

/-- Mutant of `barrettReduceTrace` dropping `+ BARRETT_HALF_R` (`arithmetic.rs:264`). -/
def barrettMutantTrace (value : Int) : BarrettTrace :=
  let t := value * BARRETT_MULTIPLIER
  let quotient := wrapI16 (ashr t BARRETT_SHIFT)
  let qProd := quotient * FIELD_MODULUS
  let result := value - qProd
  { t, quotient, qProd, result }

def witnessV : Int := -3329

end BugInjection.Mutants.BarrettRoundingBiasDrop
