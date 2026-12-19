import BugInjection.Historical.IncrementalPk2NonCanonical.Disproof
import BugInjection.Historical.IncrementalStateOutOfRange.Disproof
import BugInjection.Historical.IncrementalUncheckedPkHash.Disproof

/-!
# Combined Historical Disproofs (`BugInjection/Proofs/HistoricalDisproofs.lean`)
-/

namespace BugInjection.Proofs

open LibcruxCodeCert.Spec

/-- Combined `0 sorry` disproof of all 3 historical `cryspen/libcrux` ML-KEM
    vulnerabilities (`ed223354be` & `76d020612c`). -/
theorem all_historical_disproofs :
    ¬ IncrementalGuardSound BugInjection.Historical.IncrementalPk2NonCanonical.mutantValidateKp validateEncapsState ∧
    ¬ IncrementalGuardSound validateIncrementalKeyPair BugInjection.Historical.IncrementalStateOutOfRange.mutantValidateState ∧
    ¬ IncrementalGuardSound BugInjection.Historical.IncrementalUncheckedPkHash.mutantValidateKp validateEncapsState :=
  ⟨BugInjection.Historical.IncrementalPk2NonCanonical.disproof,
   BugInjection.Historical.IncrementalStateOutOfRange.disproof,
   BugInjection.Historical.IncrementalUncheckedPkHash.disproof⟩

end BugInjection.Proofs
