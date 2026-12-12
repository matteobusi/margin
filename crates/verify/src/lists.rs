//! Signed trust lists, k of n (roadmap Phase 0.3).
//!
//! A trust list (`checkers.json`, `envs.json`) is accepted only if at least `k` distinct
//! signers from a set the verifier chose have signed its exact bytes. Each signer rebuilt
//! the image IDs or environment roots independently before signing.
//!
//! Signatures are ML-DSA-87 (FIPS 204, pure, empty context) over the file's bytes, in
//! files next to the list: `<list>.ml-dsa-87.sig` or `<list>.<signer>.ml-dsa-87.sig`.
//! They are the same format as release signatures (`margin-envbuild release-sign`), so
//! OpenSSL 3.5+ checks them too:
//!
//! ```text
//! openssl pkeyutl -verify -pubin -inkey signer.pem -rawin -in checkers.json -sigfile checkers.json.ml-dsa-87.sig
//! ```
//!
//! Signers file (JSON): `[{"name": "...", "pem": "-----BEGIN PUBLIC KEY-----\n..."}]`.

use serde::Deserialize;
use std::path::Path;

#[derive(Clone, Debug, Deserialize)]
pub struct Signer {
    pub name: String,
    /// ML-DSA-87 public key, PEM SubjectPublicKeyInfo.
    pub pem: String,
}

pub fn load_signers(json: &str) -> Result<Vec<Signer>, serde_json::Error> {
    serde_json::from_str(json)
}

/// Names of the signers whose signature over `list` is among `sigs`, if there are at
/// least `threshold` of them (each signer counts once).
pub fn check_signed(list: &[u8], sigs: &[Vec<u8>], signers: &[Signer], threshold: usize) -> Result<Vec<String>, String> {
    if threshold == 0 {
        return Err("threshold must be at least 1".into());
    }
    let mut ok: Vec<String> = Vec::new();
    for s in signers {
        if ok.contains(&s.name) {
            continue;
        }
        if sigs.iter().any(|sig| crate::release::verify(&s.pem, list, sig).is_ok()) {
            ok.push(s.name.clone());
        }
    }
    if ok.len() >= threshold {
        Ok(ok)
    } else {
        Err(format!("{} of {threshold} required signatures (valid: {})", ok.len(), if ok.is_empty() { "none".into() } else { ok.join(", ") }))
    }
}

/// The signature files next to `list`: `<list>.ml-dsa-87.sig` and `<list>.*.ml-dsa-87.sig`.
pub fn signature_files(list: &Path) -> std::io::Result<Vec<Vec<u8>>> {
    let dir = list.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let base = list.file_name().and_then(|n| n.to_str()).unwrap_or_default().to_string();
    let mut out = Vec::new();
    for entry in std::fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with(&format!("{base}.")) && name.ends_with(".ml-dsa-87.sig") {
            out.push(std::fs::read(entry.path())?);
        }
    }
    Ok(out)
}

/// Read a list file and check its signatures.
pub fn read_signed(list: &Path, signers: &[Signer], threshold: usize) -> Result<(String, Vec<String>), String> {
    let bytes = std::fs::read(list).map_err(|e| format!("{}: {e}", list.display()))?;
    let sigs = signature_files(list).map_err(|e| format!("{}: {e}", list.display()))?;
    let names = check_signed(&bytes, &sigs, signers, threshold).map_err(|e| format!("{}: {e}", list.display()))?;
    let text = String::from_utf8(bytes).map_err(|_| format!("{}: not UTF-8", list.display()))?;
    Ok((text, names))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn signer(name: &str, seed: u8) -> (Signer, [u8; 32]) {
        let seed = [seed; 32];
        (Signer { name: name.into(), pem: crate::release::public_key_pem(&seed) }, seed)
    }

    #[test]
    fn k_of_n() {
        let list = br#"[{"name":"x","image_id":"00"}]"#;
        let (a, sa) = signer("a", 1);
        let (b, sb) = signer("b", 2);
        let (c, _) = signer("c", 3);
        let signers = [a, b, c];
        let sig_a = crate::release::sign(&sa, list);
        let sig_b = crate::release::sign(&sb, list);

        assert_eq!(check_signed(list, std::slice::from_ref(&sig_a), &signers, 1).unwrap(), vec!["a"]);
        assert!(check_signed(list, std::slice::from_ref(&sig_a), &signers, 2).is_err());
        // The same signature twice counts once.
        assert!(check_signed(list, &[sig_a.clone(), sig_a.clone()], &signers, 2).is_err());
        assert_eq!(check_signed(list, &[sig_b, sig_a.clone()], &signers, 2).unwrap(), vec!["a", "b"]);
        // A changed list, or a signer not in the set, does not count.
        assert!(check_signed(b"[]", std::slice::from_ref(&sig_a), &signers, 1).is_err());
        let (_, sx) = signer("x", 9);
        assert!(check_signed(list, &[crate::release::sign(&sx, list)], &signers, 1).is_err());
        assert!(check_signed(list, &[sig_a], &signers, 0).is_err());
    }
}
