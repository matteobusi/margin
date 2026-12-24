//! The verifier: `margin_core::verifier::verify`, with real receipts, signatures and lists.
//!
//! What this crate is trusted with (`OutsideSays` in `core/lean/MarginCore/Real/Host.lean`):
//! - `receipt`: RISC Zero's verifier passed for the image and the journal's bytes;
//! - `lists_signed`: the lists were read from files that the key signed.
//!
//! The journal and the leaves that come with a receipt are only proposed: the core encodes
//! them again.
use margin_core::ce::{Decl, Name};
use margin_core::data::{Item, Own};
use margin_core::encode::{Digest, KernelId};
use margin_core::real::{Outside, Real};
use margin_run::{keys::Signature, Jr};
use risc0_zkvm::{InnerReceipt, Receipt, SuccinctReceiptVerifierParameters};
use serde::{Deserialize, Serialize};

pub mod check;
pub mod file;
pub mod lists;
pub mod show;
use lists::{Extra, Lists, Policy, SignedLists};

pub type Leaf = Item<Name, Decl>;

/// What an owner publishes, with the receipt.
#[derive(Clone, Serialize, Deserialize)]
pub struct Published {
    pub journal: Jr,
    pub leaves: Vec<Leaf>,
}

struct Received<'a> {
    receipt: &'a Receipt,
    extra: &'a Extra,
    lists: Option<&'a SignedLists>,
}

impl Outside for Received<'_> {
    fn sha256(x: &[u8]) -> Digest {
        margin_run::sha256(x)
    }
    /// A verifier runs no kernel.
    fn kernel_accepts(_: &KernelId, _: &[Leaf], _: &[Own<Name, Decl, Digest>]) -> bool {
        false
    }
    /// The receipt is succinct (any other kind tells how long the run was), its control root
    /// is the one that every entry of the image names, and it verifies.
    fn receipt(&self, image: &Digest, journal: &[u8]) -> bool {
        let root: Digest = SuccinctReceiptVerifierParameters::default().control_root.into();
        matches!(self.receipt.inner, InnerReceipt::Succinct(_))
            && self.extra.control_roots.iter().all(|(i, r)| i != image || *r == root)
            && self.receipt.journal.bytes == journal
            && self.receipt.verify(*image).is_ok()
    }
    /// A verifier checks no approval: the guest did.
    fn signed(&self, _: &Digest, _: &[u8]) -> bool {
        false
    }
    /// `read_lists` checked the signature: only of the lists that it gave, so of no other value.
    fn lists_signed(&self, key: &Digest, l: &Lists) -> bool {
        self.lists.is_some_and(|s| std::ptr::eq(l, &s.lists) && s.signer == *key)
    }
}

/// **Whether to accept `receipt` at time `now` (seconds since 1970)**, shown what is `published`.
pub fn verify(
    policy: &Policy,
    lists: Option<&SignedLists>,
    extra: &Extra,
    now: u64,
    receipt: &Receipt,
    published: &Published,
) -> Result<(), String> {
    let none = Lists { sequence: 0, not_after: 0, images: vec![], envs: vec![] };
    let l = lists.map_or(&none, |s| &s.lists);
    let host = Real { outside: Received { receipt, extra, lists } };
    let Published { journal, leaves } = published;
    margin_core::verifier::verify(&host, policy, now, l, journal.self_id, journal, leaves)
        .map_err(|e| format!("{e:?}"))?;
    // The guest checked this too: a reader need not rely on it to trust what is shown.
    if !leaves.iter().all(|x| margin_core::table::decl_ok(&x.decl)) {
        return Err("a term is not given by its table".into());
    }
    Ok(())
}

/// The signature that a list key gives the manifest `manifest.json`.
pub fn sign_lists(secret: &[u8; 32], manifest: &[u8]) -> Signature {
    let mut message = Vec::new();
    margin_core::encode::bytes(b"margin/lists/v2", &mut message);
    margin_core::encode::digest(&margin_run::sha256(manifest), &mut message);
    margin_run::keys::sign(secret, &message)
}
