//! Merkle trees of RFC 9162's shape: roots, audit paths and absence proofs.
use crate::data::{Absence, EnvTrees, NameLeaf, Path};
use crate::host::Host;

/// The largest power of two below `n`, for `n >= 2`.
fn split(n: usize) -> usize {
    let mut k = 1;
    while k < n - k {
        k += k;
    }
    k
}

/// The root of the tree over the leaf hashes `l`.
pub fn root<H: Host>(l: &[H::Digest]) -> H::Digest {
    if l.len() == 0 {
        H::hash_empty()
    } else if l.len() == 1 {
        l[0]
    } else {
        let k = split(l.len());
        H::hash_node(root::<H>(&l[..k]), root::<H>(&l[k..]))
    }
}

/// The root that `siblings` give for the leaf hash `leaf` at `index`, in a tree whose last
/// index is `last`. `None` if there are too few or too many siblings.
fn climb<H: Host>(
    mut index: usize,
    mut last: usize,
    leaf: H::Digest,
    siblings: &[H::Digest],
) -> Option<H::Digest> {
    let mut hash = leaf;
    let mut used = 0;
    while last != 0 {
        // The last node of a level, at an even index, has no sibling: it moves up as it is.
        if index % 2 == 1 || index != last {
            if used == siblings.len() {
                return None;
            }
            if index % 2 == 1 {
                hash = H::hash_node(siblings[used], hash);
            } else {
                hash = H::hash_node(hash, siblings[used]);
            }
            used += 1;
        }
        index /= 2;
        last /= 2;
    }
    if used == siblings.len() {
        Some(hash)
    } else {
        None
    }
}

/// Whether `path` proves that the tree of root `root` with `count` leaves has the leaf
/// hash `leaf` at `path.index`.
pub fn on_root<H: Host>(
    root: H::Digest,
    count: usize,
    leaf: H::Digest,
    path: &Path<H::Digest>,
) -> bool {
    if path.index < count {
        match climb::<H>(path.index, count - 1, leaf, &path.siblings) {
            Some(r) => H::digest_eq(r, root),
            None => false,
        }
    } else {
        false
    }
}

fn has_name_leaf<H: Host>(env: &EnvTrees<H::Digest>, l: &NameLeaf<H::Digest>) -> bool {
    on_root::<H>(env.names, env.name_count, H::hash_env_name(l.name, l.key), &l.path)
}

/// Whether `proof` shows that no declaration of the environment defines the name with
/// hash `h`: the name tree is sorted, and its neighbours of `h` are adjacent.
pub fn is_absent<H: Host>(
    env: &EnvTrees<H::Digest>,
    h: H::Digest,
    proof: &Absence<H::Digest>,
) -> bool {
    match proof {
        Absence::Between(a, b) => {
            has_name_leaf::<H>(env, a)
                && has_name_leaf::<H>(env, b)
                && b.path.index - 1 == a.path.index
                && H::digest_lt(a.name, h)
                && H::digest_lt(h, b.name)
        }
        Absence::BelowFirst(b) => {
            has_name_leaf::<H>(env, b) && b.path.index == 0 && H::digest_lt(h, b.name)
        }
        Absence::AboveLast(a) => {
            has_name_leaf::<H>(env, a)
                && a.path.index == env.name_count - 1
                && H::digest_lt(a.name, h)
        }
        Absence::EmptyTree => env.name_count == 0,
    }
}
