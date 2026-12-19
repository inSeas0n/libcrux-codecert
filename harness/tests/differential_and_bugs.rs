#![forbid(unsafe_code)]
//! Differential conformance and BugInjection regression suite for `cryspen/libcrux` ML-KEM.
//!
//! Covers:
//!   - Clean ML-KEM-512 / 768 / 1024 portable round-trip + canonical public-key validation
//!   - Clean incremental ML-KEM-768 round-trip + FIPS 203 NTT algebraic parity
//!   - 9 explicit bug-detection gates (`H1`..`H3` historical + `M1`..`M6` mutants) that pass
//!     on clean upstream `ba253df469` and fail with explicit `WITNESS_*` tokens when the
//!     corresponding patch in `BugInjection/patches/` is applied inside an isolated TempDir.

use std::panic::{catch_unwind, AssertUnwindSafe};

use libcrux_codecert_harness::{
    decode_10, decode_12, det_seed_32, det_seed_64, encode_12, fips203_decompress, fips203_ntt,
    fnv1a_64, Q_U16,
};
use libcrux_ml_kem::{mlkem1024, mlkem512, mlkem768};

/// Run a bug-detection body and convert ANY panic (including internal `debug_assert!` or
/// arithmetic overflow triggered by an injected mutant) into a deterministic `WITNESS_*` panic.
fn assert_with_witness<F: FnOnce()>(token: &str, f: F) {
    if let Err(payload) = catch_unwind(AssertUnwindSafe(f)) {
        let msg = if let Some(s) = payload.downcast_ref::<&str>() {
            (*s).to_string()
        } else if let Some(s) = payload.downcast_ref::<String>() {
            s.clone()
        } else {
            "non-string panic".to_string()
        };
        if msg.contains(token) {
            panic!("{msg}");
        } else {
            panic!("{token}: inner panic: {msg}");
        }
    }
}

/// Golden portable ML-KEM-768 stream digest across 16 deterministic `(keygen, encaps)` pairs.
/// Pinning the exact FIPS 203 byte outputs (pk, ct, ss) catches any subtle rounding/arithmetic
/// divergence including the 1-in-3329 `fe=104` / `fe=1250` off-by-one compression mutant `M3`.
fn portable_mlkem768_golden_digest() -> u64 {
    let mut acc: Vec<u8> = Vec::with_capacity(16 * (1184 + 1088 + 32));
    for idx in 0..16u8 {
        let kp = mlkem768::portable::generate_key_pair(det_seed_64(idx));
        assert!(
            mlkem768::portable::validate_public_key(kp.public_key()),
            "generated portable ML-KEM-768 pk failed validate_public_key at idx={idx}"
        );
        let (ct, ss_enc) = mlkem768::portable::encapsulate(kp.public_key(), det_seed_32(idx));
        let ss_dec = mlkem768::portable::decapsulate(kp.private_key(), &ct);
        assert_eq!(ss_dec, ss_enc, "round-trip shared secret mismatch at idx={idx}");
        acc.extend_from_slice(kp.pk());
        acc.extend_from_slice(ct.as_slice());
        acc.extend_from_slice(&ss_enc);
    }
    fnv1a_64(&acc)
}

// Verified FIPS 203 golden digest on clean upstream cryspen/libcrux@ba253df469 (16 seeds).
const EXPECTED_MLKEM768_GOLDEN_DIGEST: u64 = 0xb4cf39c435ff8b37;

#[test]
fn test_differential_fips203_primitives_and_api_parity() {
    // Verify FIPS 203 portable vs default multiplexing API byte-for-byte parity across 512/768/1024.
    let kp_p = mlkem768::portable::generate_key_pair(det_seed_64(7));
    let kp_d = mlkem768::generate_key_pair(det_seed_64(7));
    assert_eq!(kp_p.pk(), kp_d.pk());
    assert_eq!(kp_p.sk(), kp_d.sk());

    let (ct_p, ss_p) = mlkem768::portable::encapsulate(kp_p.public_key(), det_seed_32(7));
    let (ct_d, ss_d) = mlkem768::encapsulate(kp_d.public_key(), det_seed_32(7));
    assert_eq!(ct_p.as_slice(), ct_d.as_slice());
    assert_eq!(ss_p, ss_d);

    // Verify all 12-bit decoded coefficients of a generated public key lie in [0, 3328].
    for poly_idx in 0..3 {
        let slice = &kp_p.pk()[poly_idx * 384..(poly_idx + 1) * 384];
        let coeffs = decode_12(slice);
        assert!(coeffs.iter().all(|&c| c < Q_U16));
        assert_eq!(&encode_12(&coeffs)[..], slice);
    }

    // Verify exact FIPS 203 Decompress_4(8) = 1665 and Decompress_4(12) = 2497 boundary witnesses.
    assert_eq!(fips203_decompress(4, 8), 1665);
    assert_eq!(fips203_decompress(4, 12), 2497);
}

#[test]
fn test_clean_mlkem_all_parameter_sets_roundtrip() {
    // ML-KEM-512
    let kp512 = mlkem512::portable::generate_key_pair(det_seed_64(1));
    assert!(mlkem512::portable::validate_public_key(kp512.public_key()));
    let (ct512, ss512) = mlkem512::portable::encapsulate(kp512.public_key(), det_seed_32(1));
    assert_eq!(mlkem512::portable::decapsulate(kp512.private_key(), &ct512), ss512);

    // ML-KEM-768
    let kp768 = mlkem768::portable::generate_key_pair(det_seed_64(2));
    assert!(mlkem768::portable::validate_public_key(kp768.public_key()));
    let (ct768, ss768) = mlkem768::portable::encapsulate(kp768.public_key(), det_seed_32(2));
    assert_eq!(mlkem768::portable::decapsulate(kp768.private_key(), &ct768), ss768);

    // ML-KEM-1024
    let kp1024 = mlkem1024::portable::generate_key_pair(det_seed_64(3));
    assert!(mlkem1024::portable::validate_public_key(kp1024.public_key()));
    let (ct1024, ss1024) = mlkem1024::portable::encapsulate(kp1024.public_key(), det_seed_32(3));
    assert_eq!(mlkem1024::portable::decapsulate(kp1024.private_key(), &ct1024), ss1024);

    // Incremental ML-KEM-768 honest round-trip
    use mlkem768::incremental::*;
    let ikp = KeyPairBytes::from_seed(det_seed_64(4));
    assert!(validate_pk_bytes(ikp.pk1(), ikp.pk2()).is_ok());
    let mut state = [0u8; encaps_state_len()];
    let mut iss = [0u8; shared_secret_size()];
    let ct1 = encapsulate1(ikp.pk1(), det_seed_32(4), &mut state, &mut iss).unwrap();
    let ct2 = encapsulate2(&state, ikp.pk2()).unwrap();
    let dec = decapsulate_incremental_key(ikp.as_ref(), &ct1, &ct2).unwrap();
    assert_eq!(dec, iss);
}

#[test]
fn test_bug_h1_incremental_pk2_non_canonical() {
    assert_with_witness("WITNESS_INCREMENTAL_PK2_NON_CANONICAL", || {
        use mlkem768::incremental::*;
        let kp = KeyPairBytes::from_seed(det_seed_64(10));
        let mut state = [0u8; encaps_state_len()];
        let mut ss = [0u8; shared_secret_size()];
        let _ct1 = encapsulate1(kp.pk1(), det_seed_32(10), &mut state, &mut ss).unwrap();

        let mut bad_pk2 = [0u8; pk2_len()];
        bad_pk2.copy_from_slice(kp.pk2());
        // Set 12-bit coefficient 0 to 3329 = 0x0d01 >= q.
        bad_pk2[0] = 0x01;
        bad_pk2[1] = (bad_pk2[1] & 0xf0) | 0x0d;

        let res = encapsulate2(&state, &bad_pk2);
        assert_eq!(
            res.err(),
            Some(Error::InvalidPublicKey),
            "WITNESS_INCREMENTAL_PK2_NON_CANONICAL: encapsulate2 accepted non-canonical pk2 c0=3329"
        );
    });
}

#[test]
fn test_bug_h2_incremental_state_out_of_range() {
    assert_with_witness("WITNESS_INCREMENTAL_STATE_OUT_OF_RANGE", || {
        use mlkem768::incremental::*;
        let kp = KeyPairBytes::from_seed(det_seed_64(11));
        let mut state = [0u8; encaps_state_len()];
        let mut ss = [0u8; shared_secret_size()];
        let _ct1 = encapsulate1(kp.pk1(), det_seed_32(11), &mut state, &mut ss).unwrap();

        // Witness 1: r_as_ntt[0] = 3329 (just outside [-3328, 3328]).
        let mut bad_r = state;
        bad_r[0..2].copy_from_slice(&3329i16.to_le_bytes());
        assert_eq!(
            encapsulate2(&bad_r, kp.pk2()).err(),
            Some(Error::InvalidState),
            "WITNESS_INCREMENTAL_STATE_OUT_OF_RANGE: encapsulate2 accepted r_as_ntt[0]=3329"
        );

        // Witness 2: error2[0] = 3 (just outside [-2, 2], offset 512*3 = 1536).
        let mut bad_e2 = state;
        bad_e2[1536..1538].copy_from_slice(&3i16.to_le_bytes());
        assert_eq!(
            encapsulate2(&bad_e2, kp.pk2()).err(),
            Some(Error::InvalidState),
            "WITNESS_INCREMENTAL_STATE_OUT_OF_RANGE: encapsulate2 accepted error2[0]=3"
        );

        // Witness 3: extreme i16::MAX in r_as_ntt[0].
        let mut bad_max = state;
        bad_max[0..2].copy_from_slice(&i16::MAX.to_le_bytes());
        assert_eq!(
            encapsulate2(&bad_max, kp.pk2()).err(),
            Some(Error::InvalidState),
            "WITNESS_INCREMENTAL_STATE_OUT_OF_RANGE: encapsulate2 accepted r_as_ntt[0]=32767"
        );
    });
}

#[test]
fn test_bug_h3_incremental_unchecked_pk_hash() {
    assert_with_witness("WITNESS_INCREMENTAL_UNCHECKED_PK_HASH", || {
        use mlkem768::incremental::*;
        let kp = KeyPairBytes::from_seed(det_seed_64(12));
        let mut state = [0u8; encaps_state_len()];
        let mut ss = [0u8; shared_secret_size()];
        let ct1 = encapsulate1(kp.pk1(), det_seed_32(12), &mut state, &mut ss).unwrap();
        let ct2 = encapsulate2(&state, kp.pk2()).unwrap();

        // Corrupt byte 0 of pk1.hash (offset 32..64 in serialized KeyPairBytes).
        let mut bad_kp = kp.as_ref().to_vec();
        bad_kp[32] ^= 0x01;

        let res = decapsulate_incremental_key(&bad_kp, &ct1, &ct2);
        assert_eq!(
            res.err(),
            Some(Error::InvalidKeyPair),
            "WITNESS_INCREMENTAL_UNCHECKED_PK_HASH: decapsulate_incremental_key accepted mismatched pk1.hash"
        );
    });
}

#[test]
fn test_bug_m1_barrett_rounding_bias() {
    assert_with_witness("WITNESS_BARRETT_ROUNDING_BIAS", || {
        // On seed_id=0 ([0,0,0,0,0x5a,0,...]), forward NTT hits a negative multiple of q
        // at poly=2, idx=92. Clean barrett_reduce yields 0 (< 3329); dropping +(BARRETT_R >> 1)
        // yields +3329, which to_unsigned_representative leaves as non-canonical 3329 in kp.sk().
        let mut seed = [0u8; 64];
        seed[4] = 0x5a;
        let kp = mlkem768::portable::generate_key_pair(seed);
        for poly_idx in 0..3 {
            let coeffs = decode_12(&kp.sk()[poly_idx * 384..(poly_idx + 1) * 384]);
            for (j, &c) in coeffs.iter().enumerate() {
                assert!(
                    c < Q_U16,
                    "WITNESS_BARRETT_ROUNDING_BIAS: non-canonical sk coeff {c} >= 3329 at poly={poly_idx}, idx={j}"
                );
            }
        }
        let got = portable_mlkem768_golden_digest();
        assert_eq!(
            got, EXPECTED_MLKEM768_GOLDEN_DIGEST,
            "WITNESS_BARRETT_ROUNDING_BIAS: portable ML-KEM-768 digest diverged (got {got:#018x})"
        );
    });
}

#[test]
fn test_bug_m2_montgomery_negated_qinv() {
    assert_with_witness("WITNESS_MONTGOMERY_NEGATED_QINV", || {
        let got = portable_mlkem768_golden_digest();
        assert_eq!(
            got, EXPECTED_MLKEM768_GOLDEN_DIGEST,
            "WITNESS_MONTGOMERY_NEGATED_QINV: portable ML-KEM-768 NTT/Montgomery digest diverged (got {got:#018x})"
        );
    });
}

#[test]
fn test_bug_m3_compress_rounding_off_by_one() {
    assert_with_witness("WITNESS_COMPRESS_ROUNDING_OFF_BY_ONE", || {
        let got = portable_mlkem768_golden_digest();
        assert_eq!(
            got, EXPECTED_MLKEM768_GOLDEN_DIGEST,
            "WITNESS_COMPRESS_ROUNDING_OFF_BY_ONE: portable ML-KEM-768 Compress_d digest diverged (got {got:#018x})"
        );
    });
}

#[test]
fn test_bug_m4_decompress_drop_rounding() {
    assert_with_witness("WITNESS_DECOMPRESS_DROP_ROUNDING", || {
        // Algebraic NTT-domain annihilator test for Decompress_10 inside public `decapsulate`:
        // For clean FIPS 203 Decompress_10(c1), set s_delta = (u_ntt[1], -u_ntt[0], 0).
        // Pointwise binomial multiplication in Z_q[X]/(X^2 - zeta_i) is commutative, so
        //   (s + s_delta)^T * u_ntt == s^T * u_ntt
        // identically on clean Decompress_10, yielding exact shared-secret recovery.
        // If Decompress_10 drops half-rounding (+ (1 << d)), u_mut != u_clean and
        //   s_delta^T * (u_mut - u_clean)
        // is pseudorandom mod 3329, causing FO implicit rejection (ss_dec != ss_enc).
        let kp = mlkem768::portable::generate_key_pair(det_seed_64(20));
        let (ct, ss_enc) = mlkem768::portable::encapsulate(kp.public_key(), det_seed_32(20));

        // Decode and decompress c1[0] and c1[1] (each 320 bytes, d=10) via FIPS 203 reference.
        let mut u0 = [0u16; 256];
        let mut u1 = [0u16; 256];
        let ct_bytes = ct.as_slice();
        let d0 = decode_10(&ct_bytes[0..320]);
        let d1 = decode_10(&ct_bytes[320..640]);
        for i in 0..256 {
            u0[i] = fips203_decompress(10, d0[i]);
            u1[i] = fips203_decompress(10, d1[i]);
        }
        let u0_ntt = fips203_ntt(&u0);
        let u1_ntt = fips203_ntt(&u1);

        // Build sk_annihilator with s'[0] = s[0] + u1_ntt, s'[1] = s[1] - u0_ntt (mod q).
        let mut sk_bytes = *kp.sk();
        let s0 = decode_12(&sk_bytes[0..384]);
        let s1 = decode_12(&sk_bytes[384..768]);
        let mut s0_new = [0u16; 256];
        let mut s1_new = [0u16; 256];
        for i in 0..256 {
            s0_new[i] = (s0[i] + u1_ntt[i]) % Q_U16;
            s1_new[i] = (s1[i] + Q_U16 - (u0_ntt[i] % Q_U16)) % Q_U16;
        }
        sk_bytes[0..384].copy_from_slice(&encode_12(&s0_new));
        sk_bytes[384..768].copy_from_slice(&encode_12(&s1_new));
        let sk_ann = mlkem768::MlKem768PrivateKey::from(sk_bytes);

        assert!(
            mlkem768::portable::validate_private_key(&sk_ann, &ct),
            "annihilator private key failed validate_private_key"
        );
        let ss_dec = mlkem768::portable::decapsulate(&sk_ann, &ct);
        assert_eq!(
            ss_dec, ss_enc,
            "WITNESS_DECOMPRESS_DROP_ROUNDING: NTT annihilator decapsulation failed (Decompress_10 diverged from FIPS 203)"
        );
    });
}

#[test]
fn test_bug_m5_ct_select_inverted_mask() {
    assert_with_witness("WITNESS_CT_SELECT_INVERTED_MASK", || {
        let kp = mlkem768::portable::generate_key_pair(det_seed_64(21));
        let (ct, ss_enc) = mlkem768::portable::encapsulate(kp.public_key(), det_seed_32(21));
        let ss_dec = mlkem768::portable::decapsulate(kp.private_key(), &ct);
        assert_eq!(
            ss_dec, ss_enc,
            "WITNESS_CT_SELECT_INVERTED_MASK: valid ciphertext decapsulation returned implicit-rejection key"
        );

        // Tampered ciphertext must NOT return ss_enc.
        let mut bad_ct_bytes = *ct.as_slice();
        bad_ct_bytes[0] ^= 0x01;
        let bad_ct = mlkem768::MlKem768Ciphertext::from(bad_ct_bytes);
        let ss_bad = mlkem768::portable::decapsulate(kp.private_key(), &bad_ct);
        assert_ne!(
            ss_bad, ss_enc,
            "WITNESS_CT_SELECT_INVERTED_MASK: tampered ciphertext returned valid shared secret"
        );
    });
}

#[test]
fn test_bug_m6_validate_pk_skip_cond_sub() {
    assert_with_witness("WITNESS_VALIDATE_PK_SKIP_COND_SUB", || {
        let kp = mlkem768::portable::generate_key_pair(det_seed_64(22));
        let mut bad_pk_bytes = *kp.pk();
        // Set 12-bit coefficient 0 to 3329 = 0x0d01 >= q.
        bad_pk_bytes[0] = 0x01;
        bad_pk_bytes[1] = (bad_pk_bytes[1] & 0xf0) | 0x0d;
        let bad_pk = mlkem768::MlKem768PublicKey::from(bad_pk_bytes);

        let accepted = mlkem768::portable::validate_public_key(&bad_pk);
        assert!(
            !accepted,
            "WITNESS_VALIDATE_PK_SKIP_COND_SUB: validate_public_key accepted non-canonical coefficient 3329"
        );
    });
}
