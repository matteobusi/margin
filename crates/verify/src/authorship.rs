//! Authorship claims.
//!
//! A receipt's journal carries an `owner` derived from a public key chosen by the
//! prover. It is part of the proven statement, so it cannot be changed after proving.
//! Anyone can copy a receipt, but only the holder of the matching secret key can sign an
//! authorship claim for it. The key reveals nothing about who the prover is, unless the
//! prover chooses to link it to an identity (for example with a signed `note`).
//!
//! The journal version fixes the signature scheme; a claim cannot choose it:
//! - version 3 and later: ML-DSA-87 (FIPS 204, post-quantum). The owner is
//!   `SHA-256("ce1/owner/ml-dsa-87" ‖ public key)` and the claim carries the public key.
//! - versions 1 and 2: Ed25519 (the owner is the public key). Not post-quantum: a
//!   quantum computer could forge these claims. Kept so older receipts stay claimable.
//!
//! The secret key is a 32-byte seed in both cases (ML-DSA `KeyGen_internal(ξ)`, Ed25519
//! secret key), so one `owner.key` file serves both.

use crate::VerifyError;
use ed25519_dalek::{Signer, SigningKey as EdSigningKey, VerifyingKey as EdVerifyingKey};
use margin_journal::Journal;
use ml_dsa::{EncodedSignature, EncodedVerifyingKey, Keypair, MlDsa87, Signature, SigningKey, VerifyingKey};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

/// Domain separation for Ed25519 authorship signatures (journal versions 1 and 2).
pub const TAG: &[u8] = b"ce1/authorship/v1";
/// Domain separation for ML-DSA-87 authorship signatures (journal version 3).
pub const TAG_V2: &[u8] = b"ce1/authorship/v2";
/// Domain separation for the owner hash of an ML-DSA-87 public key.
pub const OWNER_TAG: &[u8] = b"ce1/owner/ml-dsa-87";
/// First journal version whose owner is an ML-DSA-87 key.
pub const ML_DSA_FROM_VERSION: u64 = 3;

/// The signature scheme of a claim (fixed by the journal version).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    Ed25519,
    MlDsa87,
}

impl Scheme {
    pub fn for_journal(j: &Journal) -> Scheme {
        if j.version >= ML_DSA_FROM_VERSION { Scheme::MlDsa87 } else { Scheme::Ed25519 }
    }
    pub fn name(self) -> &'static str {
        match self {
            Scheme::Ed25519 => "ed25519",
            Scheme::MlDsa87 => "ml-dsa-87",
        }
    }
    pub fn post_quantum(self) -> bool {
        self == Scheme::MlDsa87
    }
}

fn default_scheme() -> String {
    Scheme::Ed25519.name().into()
}

/// A signed authorship claim for one receipt.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Authorship {
    /// `ml-dsa-87` or `ed25519` (claims without this field are Ed25519).
    #[serde(default = "default_scheme")]
    pub scheme: String,
    /// SHA-256 of the journal bytes, hex.
    pub journal_sha256: String,
    /// Free text signed together with the claim (for example "this is Alice").
    #[serde(default)]
    pub note: String,
    /// ML-DSA-87 public key, hex (its hash is the journal owner). Empty for Ed25519, whose
    /// owner is the public key itself.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub public_key: String,
    /// Signature, hex.
    pub signature: String,
}

pub fn journal_sha256(j: &Journal) -> [u8; 32] {
    Sha256::digest(j.encode()).into()
}

fn message(tag: &[u8], journal_hash: &[u8; 32], note: &str) -> Vec<u8> {
    let mut m = Vec::with_capacity(tag.len() + 32 + 8 + note.len());
    m.extend_from_slice(tag);
    m.extend_from_slice(journal_hash);
    m.extend_from_slice(&(note.len() as u64).to_le_bytes());
    m.extend_from_slice(note.as_bytes());
    m
}

fn ml_dsa_key(secret: &[u8; 32]) -> SigningKey<MlDsa87> {
    SigningKey::<MlDsa87>::from_seed(&(*secret).into())
}

/// The ML-DSA-87 public key (2,592 bytes) for a 32-byte secret seed.
pub fn ml_dsa_public_key(secret: &[u8; 32]) -> Vec<u8> {
    ml_dsa_key(secret).verifying_key().encode().to_vec()
}

/// The journal owner of an ML-DSA-87 public key.
pub fn owner_of(public_key: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(OWNER_TAG);
    h.update(public_key);
    h.finalize().into()
}

/// The journal `owner` for a 32-byte secret key (current journal version: ML-DSA-87).
pub fn owner(secret: &[u8; 32]) -> [u8; 32] {
    owner_of(&ml_dsa_public_key(secret))
}

/// The Ed25519 public key (the owner of version 1 and 2 journals) for a secret key.
pub fn ed25519_public_key(secret: &[u8; 32]) -> [u8; 32] {
    EdSigningKey::from_bytes(secret).verifying_key().to_bytes()
}

/// Sign an authorship claim, with the scheme the journal's version requires. Fails if
/// `secret` does not belong to the journal's owner.
pub fn sign(secret: &[u8; 32], journal: &Journal, note: &str) -> Result<Authorship, VerifyError> {
    let not_owner = || Err(VerifyError::Authorship("this key is not the receipt's owner".into()));
    let h = journal_sha256(journal);
    let scheme = Scheme::for_journal(journal);
    let (public_key, signature) = match scheme {
        Scheme::MlDsa87 => {
            let key = ml_dsa_key(secret);
            let pk = key.verifying_key().encode();
            if owner_of(&pk) != journal.owner {
                return not_owner();
            }
            let sig = key
                .expanded_key()
                .sign_deterministic(&message(TAG_V2, &h, note), &[])
                .map_err(|_| VerifyError::Authorship("ML-DSA signing failed".into()))?;
            (hex::encode(pk), hex::encode(sig.encode()))
        }
        Scheme::Ed25519 => {
            let key = EdSigningKey::from_bytes(secret);
            if key.verifying_key().to_bytes() != journal.owner {
                return not_owner();
            }
            (String::new(), hex::encode(key.sign(&message(TAG, &h, note)).to_bytes()))
        }
    };
    Ok(Authorship { scheme: scheme.name().into(), journal_sha256: hex::encode(h), note: note.into(), public_key, signature })
}

/// Check an authorship claim against a journal (which must come from a verified receipt).
/// Returns the scheme, so callers can say whether the claim is post-quantum.
pub fn verify(journal: &Journal, a: &Authorship) -> Result<Scheme, VerifyError> {
    let bad = |m: &str| Err(VerifyError::Authorship(m.into()));
    if journal.owner == [0; 32] {
        return bad("the receipt has no owner key");
    }
    let scheme = Scheme::for_journal(journal);
    if a.scheme != scheme.name() {
        return bad(&format!("this receipt's claims must use {}, not {}", scheme.name(), a.scheme));
    }
    let h = journal_sha256(journal);
    if !a.journal_sha256.eq_ignore_ascii_case(&hex::encode(h)) {
        return bad("the claim is for a different receipt");
    }
    let Ok(sig_bytes) = hex::decode(&a.signature) else { return bad("signature is not hex") };
    match scheme {
        Scheme::MlDsa87 => {
            let Ok(pk_bytes) = hex::decode(&a.public_key) else { return bad("public key is not hex") };
            if owner_of(&pk_bytes) != journal.owner {
                return bad("the claim's public key is not the receipt's owner");
            }
            let Ok(pk) = EncodedVerifyingKey::<MlDsa87>::try_from(pk_bytes.as_slice()) else {
                return bad("malformed ML-DSA-87 public key");
            };
            let Some(sig) = EncodedSignature::<MlDsa87>::try_from(sig_bytes.as_slice()).ok().and_then(|e| Signature::decode(&e))
            else {
                return bad("malformed signature");
            };
            if VerifyingKey::<MlDsa87>::decode(&pk).verify_with_context(&message(TAG_V2, &h, &a.note), &[], &sig) {
                Ok(scheme)
            } else {
                bad("signature does not verify")
            }
        }
        Scheme::Ed25519 => {
            if !a.public_key.is_empty() {
                return bad("an Ed25519 claim carries no separate public key");
            }
            let Ok(sig) = ed25519_dalek::Signature::from_slice(&sig_bytes) else { return bad("malformed signature") };
            let Ok(vk) = EdVerifyingKey::from_bytes(&journal.owner) else {
                return bad("owner is not a valid Ed25519 key");
            };
            vk.verify_strict(&message(TAG, &h, &a.note), &sig).map(|_| scheme).or_else(|_| bad("signature does not verify"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn journal(version: u64, owner: [u8; 32]) -> Journal {
        Journal {
            version,
            checker: "test".into(),
            env_root: [1; 32],
            owner,
            claims: vec![vec![1, 2, 3]],
            stmt_cone: vec![],
            axioms: vec![],
            assumed_id: [0; 32],
        }
    }

    fn check(j: &Journal, sk: &[u8; 32], scheme: Scheme) {
        let a = sign(sk, j, "I wrote this").unwrap();
        assert_eq!(verify(j, &a).unwrap(), scheme);
        // Tampered note, other receipt, wrong key, no owner, wrong scheme.
        assert!(verify(j, &Authorship { note: "someone else".into(), ..a.clone() }).is_err());
        let mut j2 = j.clone();
        j2.claims[0][0] = 9;
        assert!(verify(&j2, &a).is_err());
        assert!(sign(&[8u8; 32], j, "").is_err());
        assert!(verify(&journal(j.version, [0; 32]), &a).is_err());
        let other = if scheme == Scheme::MlDsa87 { "ed25519" } else { "ml-dsa-87" };
        assert!(verify(j, &Authorship { scheme: other.into(), ..a.clone() }).is_err());
    }

    #[test]
    fn ml_dsa_claims() {
        let sk = [7u8; 32];
        let j = journal(margin_journal::VERSION, owner(&sk));
        check(&j, &sk, Scheme::MlDsa87);
        // Another key's public key, even with a valid signature, is not the owner.
        let other = [9u8; 32];
        let a = sign(&other, &journal(margin_journal::VERSION, owner(&other)), "").unwrap();
        assert!(verify(&j, &Authorship { journal_sha256: hex::encode(journal_sha256(&j)), ..a }).is_err());
    }

    #[test]
    fn ed25519_claims_on_older_journals() {
        let sk = [7u8; 32];
        let j = journal(2, ed25519_public_key(&sk));
        check(&j, &sk, Scheme::Ed25519);
        // An old claim file (no `scheme` field) still parses as Ed25519.
        let a = sign(&sk, &j, "").unwrap();
        let mut v: serde_json::Value = serde_json::to_value(&a).unwrap();
        v.as_object_mut().unwrap().remove("scheme");
        let old: Authorship = serde_json::from_value(v).unwrap();
        assert_eq!(verify(&j, &old).unwrap(), Scheme::Ed25519);
    }

    #[test]
    fn no_downgrade() {
        // A version 3 receipt whose owner happens to be some Ed25519 key's public key still
        // only accepts ML-DSA-87 claims.
        let sk = [7u8; 32];
        let j = journal(3, ed25519_public_key(&sk));
        let a = sign(&sk, &journal(2, ed25519_public_key(&sk)), "").unwrap();
        let a = Authorship { journal_sha256: hex::encode(journal_sha256(&j)), ..a };
        assert!(verify(&j, &a).is_err());
        assert!(sign(&sk, &j, "").is_err());
    }
}
