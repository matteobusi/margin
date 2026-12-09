//! Release signatures: ML-DSA-87 (FIPS 204, pure, empty context, deterministic) over the
//! release's checksum files, interoperable with OpenSSL 3.5+:
//!
//! ```text
//! openssl pkeyutl -verify -pubin -inkey release-signing.pem -rawin -in SHA256SUMS-linux -sigfile SHA256SUMS-linux.ml-dsa-87.sig
//! ```
//!
//! The signing key is a 32-byte seed (FIPS 204 `KeyGen_internal(ξ)`), kept offline.

use ml_dsa::{EncodedSignature, EncodedVerifyingKey, Keypair, MlDsa87, Signature, SigningKey, VerifyingKey};

/// DER prefix of a SubjectPublicKeyInfo for ML-DSA-87 (OID 2.16.840.1.101.3.4.3.19,
/// RFC 9881) holding a 2,592-byte key.
const SPKI_PREFIX: [u8; 22] = [
    0x30, 0x82, 0x0a, 0x32, // SEQUENCE, 2610 bytes
    0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x13, // AlgorithmIdentifier
    0x03, 0x82, 0x0a, 0x21, 0x00, // BIT STRING, 2593 bytes, no unused bits
];

fn key(seed: &[u8; 32]) -> SigningKey<MlDsa87> {
    SigningKey::<MlDsa87>::from_seed(&(*seed).into())
}

/// The release public key as a PEM SubjectPublicKeyInfo.
pub fn public_key_pem(seed: &[u8; 32]) -> String {
    let mut der = SPKI_PREFIX.to_vec();
    der.extend_from_slice(&key(seed).verifying_key().encode());
    let b64 = base64(&der);
    let mut pem = String::from("-----BEGIN PUBLIC KEY-----\n");
    for line in b64.as_bytes().chunks(64) {
        pem.push_str(core::str::from_utf8(line).unwrap());
        pem.push('\n');
    }
    pem.push_str("-----END PUBLIC KEY-----\n");
    pem
}

/// Sign `data` (4,627-byte signature).
pub fn sign(seed: &[u8; 32], data: &[u8]) -> Vec<u8> {
    key(seed).expanded_key().sign_deterministic(data, &[]).expect("empty context").encode().to_vec()
}

/// Verify a signature against a PEM public key from [`public_key_pem`].
pub fn verify(pem: &str, data: &[u8], sig: &[u8]) -> Result<(), String> {
    let b64: String = pem.lines().filter(|l| !l.starts_with("-----")).collect();
    let der = unbase64(b64.trim()).ok_or("public key: bad base64")?;
    let pk = der.strip_prefix(&SPKI_PREFIX[..]).ok_or("not an ML-DSA-87 public key")?;
    let pk = EncodedVerifyingKey::<MlDsa87>::try_from(pk).map_err(|_| "ML-DSA-87 public key: wrong length")?;
    let sig = EncodedSignature::<MlDsa87>::try_from(sig)
        .ok()
        .and_then(|s| Signature::decode(&s))
        .ok_or("malformed signature")?;
    if VerifyingKey::<MlDsa87>::decode(&pk).verify_with_context(data, &[], &sig) {
        Ok(())
    } else {
        Err("signature does not verify".into())
    }
}

const B64: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn base64(data: &[u8]) -> String {
    let mut out = String::new();
    for c in data.chunks(3) {
        let n = (c[0] as u32) << 16 | (*c.get(1).unwrap_or(&0) as u32) << 8 | *c.get(2).unwrap_or(&0) as u32;
        for i in 0..4 {
            out.push(if i <= c.len() { B64[(n >> (18 - 6 * i) & 63) as usize] as char } else { '=' });
        }
    }
    out
}

fn unbase64(s: &str) -> Option<Vec<u8>> {
    let s = s.trim_end_matches('=');
    let mut out = Vec::new();
    let (mut acc, mut bits) = (0u32, 0);
    for ch in s.bytes() {
        acc = acc << 6 | B64.iter().position(|&b| b == ch)? as u32;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((acc >> bits) as u8);
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sign_and_verify() {
        let seed = [5u8; 32];
        let pem = public_key_pem(&seed);
        let sig = sign(&seed, b"abc  margin-linux-x86_64\n");
        assert_eq!(sig.len(), 4627);
        verify(&pem, b"abc  margin-linux-x86_64\n", &sig).unwrap();
        assert!(verify(&pem, b"abd  margin-linux-x86_64\n", &sig).is_err());
        assert!(verify(&public_key_pem(&[6u8; 32]), b"abc  margin-linux-x86_64\n", &sig).is_err());
    }

    #[test]
    fn base64_roundtrip() {
        for n in 0..10 {
            let d: Vec<u8> = (0..n as u8).map(|i| i.wrapping_mul(37)).collect();
            assert_eq!(unbase64(&base64(&d)).unwrap(), d);
        }
        assert_eq!(base64(b"Man"), "TWFu");
        assert_eq!(base64(b"Ma"), "TWE=");
    }
}
