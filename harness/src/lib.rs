#![forbid(unsafe_code)]
//! Reference FIPS 203 / Lean-mirror arithmetic helpers for `libcrux-codecert`.
//!
//! Strictly `#![forbid(unsafe_code)]`: contributes `0` Tier-1 `unsafe` LOC to the
//! trust boundary while providing clean FIPS 203 decoding, NTT, compression, and
//! deterministic FNV-1a digest helpers for differential and bug-reintroduction tests.

pub const Q: i32 = 3329;
pub const Q_U16: u16 = 3329;

/// Modular exponentiation `base^exp mod Q`.
pub fn mod_pow(mut base: i32, mut exp: u32) -> i32 {
    let mut acc: i32 = 1;
    base = base.rem_euclid(Q);
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * base).rem_euclid(Q);
        }
        base = (base * base).rem_euclid(Q);
        exp >>= 1;
    }
    acc
}

/// 7-bit bit reversal matching `LibcruxCodeCert.Spec.Constants.bitRev7`.
pub fn bit_rev_7(k: u32) -> u32 {
    let mut r = 0u32;
    for i in 0..7 {
        if ((k >> i) & 1) != 0 {
            r |= 1 << (6 - i);
        }
    }
    r
}

/// Standard FIPS 203 forward NTT (Algorithm 9) over `Z_3329[X]/(X^256 + 1)`.
pub fn fips203_ntt(input: &[u16; 256]) -> [u16; 256] {
    let mut f: [i32; 256] = core::array::from_fn(|i| i32::from(input[i]) % Q);
    let mut i_zeta: u32 = 1;
    let mut len: usize = 128;
    while len >= 2 {
        let mut start = 0usize;
        while start < 256 {
            let zeta = mod_pow(17, bit_rev_7(i_zeta));
            i_zeta += 1;
            for j in start..start + len {
                let t = (zeta * f[j + len]).rem_euclid(Q);
                f[j + len] = (f[j] - t).rem_euclid(Q);
                f[j] = (f[j] + t).rem_euclid(Q);
            }
            start += 2 * len;
        }
        len /= 2;
    }
    core::array::from_fn(|i| f[i] as u16)
}

/// FIPS 203 `Decompress_d(y) = floor((q * y + 2^(d-1)) / 2^d)`.
pub fn fips203_decompress(d: u32, y: u16) -> u16 {
    let num = (u32::from(Q_U16) * u32::from(y) + (1u32 << (d - 1))) >> d;
    num as u16
}

/// FIPS 203 `ByteDecode_10` for a 320-byte packed 256-coefficient polynomial.
pub fn decode_10(bytes: &[u8]) -> [u16; 256] {
    assert_eq!(bytes.len(), 320);
    let mut out = [0u16; 256];
    for (chunk_idx, c) in bytes.chunks_exact(5).enumerate() {
        let v: u64 = u64::from(c[0])
            | (u64::from(c[1]) << 8)
            | (u64::from(c[2]) << 16)
            | (u64::from(c[3]) << 24)
            | (u64::from(c[4]) << 32);
        for j in 0..4 {
            out[chunk_idx * 4 + j] = ((v >> (10 * j)) & 0x3ff) as u16;
        }
    }
    out
}

/// FIPS 203 `ByteDecode_12` for a 384-byte packed 256-coefficient polynomial.
pub fn decode_12(bytes: &[u8]) -> [u16; 256] {
    assert_eq!(bytes.len(), 384);
    let mut out = [0u16; 256];
    for (idx, b) in bytes.chunks_exact(3).enumerate() {
        let (b0, b1, b2) = (u16::from(b[0]), u16::from(b[1]), u16::from(b[2]));
        out[2 * idx] = b0 | ((b1 & 0x0f) << 8);
        out[2 * idx + 1] = (b1 >> 4) | (b2 << 4);
    }
    out
}

/// FIPS 203 `ByteEncode_12` for a 256-coefficient polynomial into 384 bytes.
pub fn encode_12(coeffs: &[u16; 256]) -> [u8; 384] {
    let mut out = [0u8; 384];
    for (idx, pair) in coeffs.chunks_exact(2).enumerate() {
        let c0 = pair[0];
        let c1 = pair[1];
        out[3 * idx] = (c0 & 0xff) as u8;
        out[3 * idx + 1] = (((c0 >> 8) & 0x0f) | ((c1 & 0x0f) << 4)) as u8;
        out[3 * idx + 2] = (c1 >> 4) as u8;
    }
    out
}

/// Deterministic 64-bit FNV-1a digest for golden byte-stream verification without external crates.
pub fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

/// Deterministic 64-byte keygen seed from a small index.
pub fn det_seed_64(idx: u8) -> [u8; 64] {
    core::array::from_fn(|i| idx.wrapping_mul(37).wrapping_add(i as u8).wrapping_mul(13) ^ 0x5a)
}

/// Deterministic 32-byte encapsulation seed from a small index.
pub fn det_seed_32(idx: u8) -> [u8; 32] {
    core::array::from_fn(|i| idx.wrapping_mul(53).wrapping_add(i as u8).wrapping_mul(17) ^ 0xa5)
}
