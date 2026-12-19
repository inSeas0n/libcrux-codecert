import LibcruxCodeCert.Spec.SecuritySpec

/-!
# BugInjection Non-Vacuity & Disproof Framework (`BugInjection/Framework.lean`)

Modeled on `google-deepmind/code-verification` (`BugInjection/Framework.lean`)
and `rbpf-codecert`. Each historical defect or realistic single-guard mutant
provides:
1. `Witness.lean` — concrete mutant operator and minimal trigger input.
2. `NonVacuity.lean` — machine-checked proof that the witness satisfies all
   domain preconditions while violating the target security postcondition.
3. `Disproof.lean` — machine-checked `0 sorry` refutation `¬ S_k mutant`.
-/

namespace BugInjection

/-- Classification of injected vulnerabilities. -/
inductive BugKind where
  | historical
  | mutant
  deriving DecidableEq, Repr

/-- Metadata descriptor for a single bug-injection case. -/
structure BugRecord where
  id : String
  kind : BugKind
  upstreamRef : String
  sourceLocation : String
  specPredicate : String
  deriving DecidableEq, Repr

end BugInjection
