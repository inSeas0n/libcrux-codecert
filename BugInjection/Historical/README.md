# `BugInjection/Historical` ML-KEM Vulnerability Corpus

| ID | Folder | Target Spec | Source Location | Patch |
|---|---|---|---|---|
| `libcrux-hist-ed223354be-pk2-non-canonical` | [IncrementalPk2NonCanonical](IncrementalPk2NonCanonical/README.md) | `IncrementalGuardSound` | `libcrux-ml-kem/src/ind_cca/incremental/types.rs:420-422` | [`revert_ed223354be_pk2_modulus_check.diff`](../patches/historical/revert_ed223354be_pk2_modulus_check.diff) |
| `libcrux-hist-ed223354be-state-bounds` | [IncrementalStateOutOfRange](IncrementalStateOutOfRange/README.md) | `IncrementalGuardSound` | `libcrux-ml-kem/src/ind_cca/incremental/types.rs:339-343` | [`revert_ed223354be_state_bounds.diff`](../patches/historical/revert_ed223354be_state_bounds.diff) |
| `libcrux-hist-76d020612c-kp-pk-hash` | [IncrementalUncheckedPkHash](IncrementalUncheckedPkHash/README.md) | `IncrementalGuardSound` | `libcrux-ml-kem/src/ind_cca/incremental/types.rs:607-609` | [`revert_76d020612c_kp_pk_hash.diff`](../patches/historical/revert_76d020612c_kp_pk_hash.diff) |
