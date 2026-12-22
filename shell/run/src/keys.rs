//! ML-DSA-87 (FIPS 204, pure, empty context) signatures (`docs/protocol.md`, "Approvals").
use margin_core::encode::{self, Digest};
use ml_dsa::signature::{Signer, Verifier};
use ml_dsa::{EncodedSignature, EncodedVerifyingKey, Keypair, MlDsa87, SigningKey, VerifyingKey};
use serde::{Deserialize, Serialize};

#[derive(Clone, Serialize, Deserialize)]
pub struct Signature {
    pub public_key: Vec<u8>,
    pub signature: Vec<u8>,
}

/// `H_{ce1/owner/ml-dsa-87}(pk)`: how a journal names an owner.
pub fn key_hash(public_key: &[u8]) -> Digest {
    let mut x = Vec::new();
    encode::bytes(b"ce1/owner/ml-dsa-87", &mut x);
    x.extend_from_slice(public_key);
    crate::sha256(&x)
}

/// Whether `s` is a signature of `message` by the key with hash `key`.
pub fn signed(key: &Digest, message: &[u8], s: &Signature) -> bool {
    if key_hash(&s.public_key) != *key {
        return false;
    }
    let Ok(pk) = EncodedVerifyingKey::<MlDsa87>::try_from(&s.public_key[..]) else {
        return false;
    };
    let Ok(sig) = EncodedSignature::<MlDsa87>::try_from(&s.signature[..]) else {
        return false;
    };
    let Some(sig) = ml_dsa::Signature::<MlDsa87>::decode(&sig) else {
        return false;
    };
    VerifyingKey::<MlDsa87>::decode(&pk).verify(message, &sig).is_ok()
}

/// The public key of a secret key (its 32-byte seed).
pub fn public_key(secret: &[u8; 32]) -> Vec<u8> {
    SigningKey::<MlDsa87>::from_seed(&(*secret).into()).verifying_key().encode().to_vec()
}

pub fn sign(secret: &[u8; 32], message: &[u8]) -> Signature {
    let signature = SigningKey::<MlDsa87>::from_seed(&(*secret).into()).sign(message);
    Signature { public_key: public_key(secret), signature: signature.encode().to_vec() }
}
