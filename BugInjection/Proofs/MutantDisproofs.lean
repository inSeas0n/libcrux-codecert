import BugInjection.Mutants.BarrettRoundingBiasDrop.Disproof
import BugInjection.Mutants.MontgomeryNegatedQInv.Disproof
import BugInjection.Mutants.CompressRoundingOffByOne.Disproof
import BugInjection.Mutants.DecompressDropHalfRounding.Disproof
import BugInjection.Mutants.CtSelectInvertedMask.Disproof
import BugInjection.Mutants.ValidatePkSkipCondSub.Disproof

/-!
# Combined Mutant Disproofs (`BugInjection/Proofs/MutantDisproofs.lean`)
-/

namespace BugInjection.Proofs

open LibcruxCodeCert.Spec

/-- Combined `0 sorry` disproof of all 6 single-guard ML-KEM mutants spanning
    `S1`, `S2`, `S3`, `S4`, `S5`, `S6`, `S7`, and `S8`. -/
theorem all_mutant_disproofs :
    ¬ BarrettReduceSound BugInjection.Mutants.BarrettRoundingBiasDrop.barrettMutantTrace ∧
    ¬ MontgomeryReduceSound BugInjection.Mutants.MontgomeryNegatedQInv.montgomeryMutantElement ∧
    ¬ NttCoreSound BugInjection.Mutants.MontgomeryNegatedQInv.nttButterflyMutant invNttButterfly nttMultiplyBinomials ∧
    ¬ CompressSound compressMessageCoefficient BugInjection.Mutants.CompressRoundingOffByOne.compressCtMutant ∧
    ¬ DecompressSound decompress1Elem BugInjection.Mutants.DecompressDropHalfRounding.decompressCtMutant ∧
    ¬ CtFoSelectSound BugInjection.Mutants.CtSelectInvertedMask.ctCompareSelectMutant ∧
    ¬ PkModulusCheckSound BugInjection.Mutants.ValidatePkSkipCondSub.validatePkMutant ∧
    ¬ UnsignedRepSound toUnsignedRepresentativeElem BugInjection.Mutants.ValidatePkSkipCondSub.condSubIdentity :=
  ⟨BugInjection.Mutants.BarrettRoundingBiasDrop.disproof,
   BugInjection.Mutants.MontgomeryNegatedQInv.disproof,
   BugInjection.Mutants.MontgomeryNegatedQInv.disproof_ntt,
   BugInjection.Mutants.CompressRoundingOffByOne.disproof,
   BugInjection.Mutants.DecompressDropHalfRounding.disproof,
   BugInjection.Mutants.CtSelectInvertedMask.disproof,
   BugInjection.Mutants.ValidatePkSkipCondSub.disproof,
   BugInjection.Mutants.ValidatePkSkipCondSub.disproof_cond_sub⟩

end BugInjection.Proofs
