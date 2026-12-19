# Comparator Configuration (`libcrux-codecert`)

Modeled on `google-deepmind/code-verification` (`comparator/symbolic.json`) and aligned
with the Palomar `Challenge.lean` / `comparator.json` convention:

- **`comparator/libcrux_mlkem.json`**: DeepMind-style challenge/solution specification naming
  all **36** curated headline theorems (`23` positive `cryspen/libcrux` ML-KEM algebraic,
  bounds, compression, NTT, serialization, constant-time, incremental, and `PQSieveCert`
  bridge theorems + `13` machine-checked `BugInjection/` disproofs) and restricting axioms to
  `["propext", "Classical.choice", "Quot.sound"]`.
- **`../comparator.json`**: Palomar `palomar-comparator-v1` root manifest with SHA-256 file
  hashes and the 5-kernel paranoid replay receipt (`con-leche`, `con-ron`,
  `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`).
- **`../Challenge.lean`**: Minimal-import top-level restatement verifying all 9 Tier-1
  `SecuritySpec.lean` definitional unfoldings by `rfl`, all 36 theorem types, and `#guard_msgs`
  exact axiom pins.

## Verification Command

```powershell
# Run from the repository root (`libcrux-codecert/`)
lake build
& "$env:USERPROFILE\.gemini\antigravity\bin\agy-verify.exe" publish-audit --repos libcrux-codecert --check-staging-meta --paranoid --palomar-ready --pretty
```
