# Failing Negative Controls (`neg/`)

All **5** Lean 4.37.0 files in this directory state mathematically false claims
violating `LibcruxCodeCert` security invariants (`S1`, `S4`, `S7`, `S8`, `S9`)
and **must fail** elaboration under:

```powershell
lake env lean -D warningAsError=true -D warn.sorry=true neg/<file>.lean
```

1. `neg_barrett_cliff_false.lean` — Falsely claims `barrettReduceTrace 31626` stays in `i16`.
2. `neg_compress_1665_false.lean` — Falsely claims the `+1665` mutant matches `fipsCompress 4 104`.
3. `neg_ct_inverted_false.lean` — Falsely claims the inverted-mask `select_ct` mutant selects `lhsS`.
4. `neg_pk_skip_condsub_false.lean` — Falsely claims `validatePkMutant` rejects `c0 = 3329`.
5. `neg_incremental_hash_false.lean` — Falsely claims `76d020612c`-reverted validator rejects tampered `pk1.hash`.
