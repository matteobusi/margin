//! The verifier: whether to accept a receipt (`docs/protocol.md`, "Verification").
use crate::data::{EnvEntry, ImageEntry, Policy, Status, TrustLists};
use crate::guest::{commits, is_read, public_leaf, public_order, It, Jr};
use crate::host::Host;
use crate::list::{all, all_below, all_prefix, any, has_kernel, map};

type Image<H> = ImageEntry<<H as Host>::Digest, <H as Host>::Kernel>;
type Env<H> = EnvEntry<<H as Host>::Digest, <H as Host>::Kernel>;
type Lists<H> = TrustLists<<H as Host>::Digest, <H as Host>::Kernel>;
type Pol<H> = Policy<<H as Host>::Digest, <H as Host>::Kernel>;

/// The check that failed.
#[cfg_attr(feature = "serde", derive(Debug, PartialEq))]
pub enum VCheck {
    ConfigOK,
    ListsOK,
    Signed,
    Recent,
    ReceiptOK,
    ImageListed,
    IsPublic,
    SelfId,
    KernelsListed,
    Policy,
    EnvListed,
    Pairs,
    Formats,
    AllLeaves,
}

fn revoked(s: &Status) -> bool {
    match s {
        Status::Revoked => true,
        _ => false,
    }
}

/// Whether each clause of `policy` has one of `kernels`.
fn meets<H: Host>(policy: &[alloc::vec::Vec<H::Kernel>], kernels: &[H::Kernel]) -> bool {
    all(policy, |c| any(c, |k| has_kernel::<H>(k, kernels)))
}

fn clauses_ok<K>(policy: &[alloc::vec::Vec<K>]) -> bool {
    policy.len() > 0 && all(policy, |c| c.len() > 0)
}

fn images_once<H: Host>(l: &[Image<H>]) -> bool {
    all_prefix(l, |before, c| !any(before, |x| H::digest_eq(x.image, c.image)))
}

fn envs_once<H: Host>(l: &[Env<H>]) -> bool {
    all_prefix(l, |before, e| !any(before, |x| H::digest_eq(x.root, e.root)))
}

fn pinned_image<H: Host>(v: &Pol<H>, i: H::Digest) -> bool {
    any(&v.pinned_images, |p| H::digest_eq(p.image, i))
}

fn pinned_env<H: Host>(v: &Pol<H>, r: H::Digest) -> bool {
    any(&v.pinned_envs, |p| H::digest_eq(p.root, r))
}

fn no_revoked_image<H: Host>(l: &[Image<H>], i: H::Digest) -> bool {
    all(l, |c| !H::digest_eq(c.image, i) || !revoked(&c.status))
}

fn no_revoked_env<H: Host>(l: &[Env<H>], r: H::Digest) -> bool {
    all(l, |e| !H::digest_eq(e.root, r) || !revoked(&e.status))
}

/// Whether the image entry `c` vouches for a receipt of image `i` with journal `j`.
fn image_ok<H: Host>(v: &Pol<H>, c: &Image<H>, i: H::Digest, j: &Jr<H>) -> bool {
    let allowed = H::allowed_axioms();
    H::digest_eq(c.image, i)
        && !revoked(&c.status)
        && all(&j.kernels, |k| has_kernel::<H>(k, &c.kernels))
        && c.format == v.format
        && c.axioms.len() == allowed.len()
        && all_below(allowed.len(), |k| {
            H::digest_eq(c.axioms[k], H::hash_name(&allowed[k]))
        })
}

/// Whether the environment entry `e` vouches for the environment of `j`.
fn env_ok<H: Host>(v: &Pol<H>, e: &Env<H>, j: &Jr<H>) -> bool {
    H::digest_eq(e.root, j.env)
        && !revoked(&e.status)
        && meets::<H>(&v.env_require, &e.checked_by)
        && e.format == v.format
}

/// The trusted entry of image `i`: the pinned one, if there is one; else the one in the
/// lists, if the verifier uses them.
fn image_listed<H: Host>(v: &Pol<H>, l: &Lists<H>, i: H::Digest, j: &Jr<H>) -> bool {
    if pinned_image::<H>(v, i) {
        any(&v.pinned_images, |c| image_ok::<H>(v, c, i, j))
    } else {
        v.use_lists && any(&l.images, |c| image_ok::<H>(v, c, i, j))
    }
}

fn env_listed<H: Host>(v: &Pol<H>, l: &Lists<H>, j: &Jr<H>) -> bool {
    if pinned_env::<H>(v, j.env) {
        any(&v.pinned_envs, |e| env_ok::<H>(v, e, j))
    } else {
        v.use_lists && any(&l.envs, |e| env_ok::<H>(v, e, j))
    }
}

/// If the image or the environment is pinned, the operator tested the pair.
fn pair_ok<H: Host>(v: &Pol<H>, i: H::Digest, j: &Jr<H>) -> bool {
    (!pinned_image::<H>(v, i) && !pinned_env::<H>(v, j.env))
        || any(&v.pairs, |p| H::digest_eq(p.image, i) && H::digest_eq(p.env, j.env))
}

fn config_ok<H: Host>(v: &Pol<H>) -> bool {
    clauses_ok(&v.require) && clauses_ok(&v.env_require)
}

/// The lists name each image and environment once; so do the pinned entries.
fn lists_ok<H: Host>(v: &Pol<H>, l: &Lists<H>) -> bool {
    images_once::<H>(&l.images)
        && envs_once::<H>(&l.envs)
        && images_once::<H>(&v.pinned_images)
        && envs_once::<H>(&v.pinned_envs)
}

fn signed<H: Host>(h: &H, v: &Pol<H>, l: &Lists<H>) -> bool {
    !v.use_lists || h.lists_signed(v.list_key, l)
}

fn recent<H: Host>(v: &Pol<H>, now: u64, l: &Lists<H>) -> bool {
    !v.use_lists || (v.min_sequence <= l.sequence && now < l.not_after)
}

/// Image `i` is trusted for `j`, and nothing revokes it (not even unsigned lists: a
/// revocation can only refuse).
fn image_trusted<H: Host>(v: &Pol<H>, l: &Lists<H>, i: H::Digest, j: &Jr<H>) -> bool {
    no_revoked_image::<H>(&v.pinned_images, i)
        && no_revoked_image::<H>(&l.images, i)
        && image_listed::<H>(v, l, i, j)
}

/// The environment of `j` is trusted, and nothing revokes it.
fn env_trusted<H: Host>(v: &Pol<H>, l: &Lists<H>, j: &Jr<H>) -> bool {
    no_revoked_env::<H>(&v.pinned_envs, j.env)
        && no_revoked_env::<H>(&l.envs, j.env)
        && env_listed::<H>(v, l, j)
}

/// `leaves` are entries, and are all the leaves of `j`, in order.
fn all_leaves<H: Host>(j: &Jr<H>, leaves: &[It<H>]) -> bool {
    all(leaves, |x| is_read::<H>(x))
        && commits::<H>(
            j,
            &map(leaves, |_, x| public_leaf::<H>(x)),
            &map(leaves, |_, x| public_order::<H>(x)),
        )
}

/// Whether every check passes but the one on the published leaves.
pub fn admit<H: Host>(
    h: &H,
    v: &Pol<H>,
    now: u64,
    l: &Lists<H>,
    i: H::Digest,
    j: &Jr<H>,
) -> Result<(), VCheck> {
    if !config_ok::<H>(v) {
        return Err(VCheck::ConfigOK);
    }
    if !lists_ok::<H>(v, l) {
        return Err(VCheck::ListsOK);
    }
    if !signed::<H>(h, v, l) {
        return Err(VCheck::Signed);
    }
    if !recent::<H>(v, now, l) {
        return Err(VCheck::Recent);
    }
    if !j.is_public {
        return Err(VCheck::IsPublic);
    }
    if !H::digest_eq(j.self_id, i) {
        return Err(VCheck::SelfId);
    }
    if !h.receipt(j) {
        return Err(VCheck::ReceiptOK);
    }
    // With `kernelsListed` and the image's part of `formats`.
    if !image_trusted::<H>(v, l, i, j) {
        return Err(VCheck::ImageListed);
    }
    if !meets::<H>(&v.require, &j.kernels) {
        return Err(VCheck::Policy);
    }
    // With the environment's part of `formats`.
    if !env_trusted::<H>(v, l, j) {
        return Err(VCheck::EnvListed);
    }
    if !pair_ok::<H>(v, i, j) {
        return Err(VCheck::Pairs);
    }
    Ok(())
}

/// **Whether to accept the receipt of image `i` with journal `j`, shown `leaves`** at time
/// `now`, with configuration `v` and trust lists `l`.
pub fn verify<H: Host>(
    h: &H,
    v: &Pol<H>,
    now: u64,
    l: &Lists<H>,
    i: H::Digest,
    j: &Jr<H>,
    leaves: &[It<H>],
) -> Result<(), VCheck> {
    if !all_leaves::<H>(j, leaves) {
        return Err(VCheck::AllLeaves);
    }
    admit::<H>(h, v, now, l, i, j)
}
