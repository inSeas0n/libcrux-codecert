# `BugInjection/Mutants` ML-KEM Vulnerability Corpus

| ID | Folder | Target Spec | Source Location | Patch |
|---|---|---|---|---|
| `libcrux-mut-barrett-rounding-bias` | [BarrettRoundingBiasDrop](BarrettRoundingBiasDrop/README.md) | `BarrettReduceSound` | `libcrux-ml-kem/src/vector/portable/arithmetic.rs:264` | [`mutant_barrett_rounding_bias.diff`](../patches/mutants/mutant_barrett_rounding_bias.diff) |
| `libcrux-mut-montgomery-negated-qinv` | [MontgomeryNegatedQInv](MontgomeryNegatedQInv/README.md) | `MontgomeryReduceSound & NttCoreSound` | `libcrux-ml-kem/src/vector/portable/arithmetic.rs:366` | [`mutant_montgomery_negated_qinv.diff`](../patches/mutants/mutant_montgomery_negated_qinv.diff) |
| `libcrux-mut-compress-rounding-off-by-one` | [CompressRoundingOffByOne](CompressRoundingOffByOne/README.md) | `CompressSound` | `libcrux-ml-kem/src/vector/portable/compress.rs:124` | [`mutant_compress_rounding_off_by_one.diff`](../patches/mutants/mutant_compress_rounding_off_by_one.diff) |
| `libcrux-mut-decompress-drop-rounding` | [DecompressDropHalfRounding](DecompressDropHalfRounding/README.md) | `DecompressSound` | `libcrux-ml-kem/src/vector/portable/compress.rs:349` | [`mutant_decompress_drop_rounding.diff`](../patches/mutants/mutant_decompress_drop_rounding.diff) |
| `libcrux-mut-ct-select-inverted-mask` | [CtSelectInvertedMask](CtSelectInvertedMask/README.md) | `CtFoSelectSound` | `libcrux-ml-kem/src/constant_time_ops.rs:176` | [`mutant_ct_select_inverted_mask.diff`](../patches/mutants/mutant_ct_select_inverted_mask.diff) |
| `libcrux-mut-validate-pk-skip-cond-sub` | [ValidatePkSkipCondSub](ValidatePkSkipCondSub/README.md) | `PkModulusCheckSound & UnsignedRepSound` | `libcrux-ml-kem/src/serialize.rs:138` | [`mutant_validate_pk_skip_cond_sub.diff`](../patches/mutants/mutant_validate_pk_skip_cond_sub.diff) |
