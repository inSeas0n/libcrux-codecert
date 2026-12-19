import BugInjection.Historical.IncrementalUncheckedPkHash.NonVacuity

namespace BugInjection.Historical.IncrementalUncheckedPkHash

open LibcruxCodeCert.Spec

/-- Machine-checked `0 sorry` disproof of `S9` (`IncrementalGuardSound`)
    when `KeyPair::from_bytes` omits the `H(ek) == pk1.hash` check (reverting `76d020612c`). -/
theorem disproof :
    ¬ IncrementalGuardSound mutantValidateKp validateEncapsState := by
  intro h
  have hnv := nonvacuous
  have hres := h.1 witnessKp hnv.1 hnv.2.1 hnv.2.2.1 hnv.2.2.2.1
  exact hnv.2.2.2.2.2 hres.2.2.2

end BugInjection.Historical.IncrementalUncheckedPkHash
