//! A run of the guest, but for the zkVM: [`run`] gives the bytes to commit.
//!
//! This is the code around `margin-core` that the guest is trusted with. In the words of
//! `core/lean/MarginCore/Real/Host.lean`:
//! - `Hashes`: [`Outside::sha256`] is SHA-256;
//! - `OutsideSays.receipt`: `verified` must say yes only to receipts that were verified;
//! - `OutsideSays.signed`: [`keys::signed`] says yes only to a signature that verifies.
use margin_core::ce::{bytes_lt, Decl, Name};
use margin_core::data::{Input, Item, Journal, Own, TrustLists};
use margin_core::encode::{self, Digest, KernelId};
use margin_core::guest;
use margin_core::real::{Outside, Real};
use margin_core::table::decl_ok;
use margin_nanoda::Hint;
use serde::{Deserialize, Serialize};
use sha2::Digest as _;
use std::cell::RefCell;

pub mod keys;

pub type Jr = Journal<Digest, KernelId, Vec<u8>>;
pub type In = Input<Name, Decl, Digest, KernelId, Vec<u8>>;

/// What the prover gives to a run: all of it is only proposed.
#[derive(Serialize, Deserialize)]
pub struct RunInput {
    pub journal: Jr,
    pub input: In,
    pub hints: Vec<Hint>,
    pub approvals: Vec<keys::Signature>,
}

pub fn sha256(x: &[u8]) -> Digest {
    sha2::Sha256::digest(x).into()
}

pub fn journal_bytes(j: &Jr) -> Vec<u8> {
    let mut out = Vec::new();
    encode::journal(j, &mut out);
    out
}

thread_local! {
    /// The hints of the run. `kernel_accepts` is a function of the declarations only, so they
    /// go around the core.
    static HINTS: RefCell<Vec<Hint>> = const { RefCell::new(Vec::new()) };
}

struct Guest<'a, V> {
    approvals: &'a [keys::Signature],
    verified: V,
}

impl<V: Fn(&Digest, &[u8]) -> bool> Outside for Guest<'_, V> {
    fn sha256(x: &[u8]) -> Digest {
        sha256(x)
    }
    /// The image has one kernel, nanoda: it runs no other (`kernelsInImage`).
    fn kernel_accepts(k: &KernelId, context: &[Item<Name, Decl>], own: &[Own<Name, Decl, Digest>]) -> bool {
        encoded(k) == encoded(&margin_nanoda::id())
            && HINTS.with_borrow(|hints| match margin_nanoda::accepts(context, own, hints) {
                Ok(()) => true,
                Err(e) => {
                    eprintln!("nanoda: {e}");
                    false
                }
            })
    }
    fn receipt(&self, image: &Digest, journal: &[u8]) -> bool {
        (self.verified)(image, journal)
    }
    fn signed(&self, owner: &Digest, message: &[u8]) -> bool {
        self.approvals.iter().any(|s| keys::signed(owner, message, s))
    }
    /// A run reads no trust lists.
    fn lists_signed(&self, _: &Digest, _: &TrustLists<Digest, KernelId>) -> bool {
        false
    }
}

fn encoded(k: &KernelId) -> Vec<u8> {
    let mut out = Vec::new();
    encode::kernel_id(k, &mut out);
    out
}

fn encoded_name(n: &Name) -> Vec<u8> {
    let mut out = Vec::new();
    encode::name(n, &mut out);
    out
}

fn strictly_sorted<T>(l: &[T], bytes: impl Fn(&T) -> Vec<u8>) -> bool {
    l.windows(2).all(|w| bytes_lt(&bytes(&w[0]), &bytes(&w[1])))
}

/// **The journal bytes that a run with input `x` commits**, or why it commits none.
/// `verified` says whether a receipt of an image with these journal bytes was verified.
pub fn run(x: RunInput, verified: impl Fn(&Digest, &[u8]) -> bool) -> Result<Vec<u8>, String> {
    let RunInput { journal, input, hints, approvals } = x;
    // What the formats want and the core does not check: it reads `kernels` and `ax(d)` as
    // sets, and text as bytes. (nanoda's adapter refuses names that are not UTF-8.)
    if !strictly_sorted(&journal.kernels, encoded) {
        return Err("kernels are not sorted".into());
    }
    if !input.items.iter().all(|x| strictly_sorted(&x.axioms, encoded_name)) {
        return Err("axioms are not sorted".into());
    }
    // One table for each term. The core checks the declarations of the environment and of the
    // module. Between them in `items` are those opened from dependencies: they are checked here.
    if !input.items.iter().skip(input.env_proofs.len()).take(input.opened.len()).all(|x| decl_ok(&x.decl)) {
        return Err("a term is not given by its table".into());
    }
    if std::str::from_utf8(&journal.module).is_err() || std::str::from_utf8(&journal.note).is_err() {
        return Err("the module's name or the note is not UTF-8".into());
    }
    HINTS.set(hints);
    let host = Real { outside: Guest { approvals: &approvals, verified } };
    match guest::check(&host, &journal, &input) {
        Ok(()) => Ok(journal_bytes(&journal)),
        Err(e) => Err(format!("{e:?}")),
    }
}
