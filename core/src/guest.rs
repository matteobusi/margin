//! The guest: whether a run may commit a journal (`docs/protocol.md`, "Run").
use crate::data::{Input, Item, Journal, Purpose, Source, Use};
use crate::host::Host;
use crate::list::{
    all, all_below, all_prefix, any, any_below, has_kernel, increasing, map, mem, same, subset,
};
use crate::tree::{is_absent, on_root, root};

type In<H> = Input<
    <H as Host>::Name,
    <H as Host>::Decl,
    <H as Host>::Digest,
    <H as Host>::Kernel,
    <H as Host>::Module,
>;
pub type Jr<H> = Journal<<H as Host>::Digest, <H as Host>::Kernel, <H as Host>::Module>;
pub type It<H> = Item<<H as Host>::Name, <H as Host>::Decl>;

type Us<H> = Use<<H as Host>::Digest, <H as Host>::Module>;

/// The check that failed.
#[cfg_attr(feature = "serde", derive(Debug, PartialEq))]
pub enum Check {
    Shape,
    EnvRoot,
    EnvOpened,
    EnvClosed,
    DepReceipts,
    DepsSameImage,
    DepsSameEnv,
    DepsPrivate,
    OpenedOnRoot,
    OpenedClosed,
    DepsUsed,
    OwnEntries,
    Fresh,
    NotReserved,
    NamesUnique,
    UserKinds,
    KernelsAccept,
    AxiomsOK,
    ExportsIn,
    IfaceCone,
    ConeClosed,
    KernelsNonempty,
    Kernels,
    Uses,
    Iface,
    DepApprovals,
    FinalApproval,
}

/// Whether `x.decl` is an entry (no theorem with its proof), and `x.names` and `x.refs` are
/// what it defines and mentions.
pub fn is_read<H: Host>(x: &It<H>) -> bool {
    H::is_entry(&x.decl, &x.decl)
        && x.names.len() > 0
        && same::<H>(&H::names(&x.decl), &x.names)
        && same::<H>(&H::refs(&x.decl), &x.refs)
}

/// Whether one of `l` defines `n`.
fn defined<H: Host>(n: &H::Name, l: &[It<H>]) -> bool {
    any(l, |x| mem::<H>(n, &x.names))
}

/// The number of environment declarations; and of these and the opened ones.
fn env_len<H: Host>(inp: &In<H>) -> usize {
    inp.env_proofs.len()
}

fn context_len<H: Host>(inp: &In<H>) -> usize {
    inp.env_proofs.len() + inp.opened.len()
}

/// The declarations are as many as their proofs, and the interface has none of the
/// environment's.
fn shape<H: Host>(inp: &In<H>) -> bool {
    inp.items.len() == context_len::<H>(inp) + inp.own.len()
        && all(&inp.iface, |p| *p >= env_len::<H>(inp))
}

// 1. Environment.

fn env_root<H: Host>(j: &Jr<H>, inp: &In<H>) -> bool {
    let e = &inp.env;
    H::digest_eq(H::hash_env_root(e.decls, e.decl_count, e.names, e.name_count), j.env)
}

fn env_opened<H: Host>(inp: &In<H>) -> bool {
    all_below(env_len::<H>(inp), |i| {
        let x = &inp.items[i];
        let proof = &inp.env_proofs[i];
        let leaf = match &proof.full {
            None => Some(H::hash_env_decl(&x.decl, &x.axioms, &x.names)),
            Some(full) => {
                if H::is_statement(&x.decl) {
                    Some(H::hash_env_statement(&x.decl, *full, &x.axioms, &x.names))
                } else {
                    None
                }
            }
        };
        match leaf {
            None => false,
            Some(leaf) => {
                H::is_safe(&x.decl)
                    && x.names.len() > 0
                    && H::name_eq(&H::key(&x.decl), &x.names[0])
                    && same::<H>(&H::refs(&x.decl), &x.refs)
                    && on_root::<H>(inp.env.decls, inp.env.decl_count, leaf, &proof.path)
            }
        }
    })
}

fn env_closed<H: Host>(inp: &In<H>) -> bool {
    all_prefix(&inp.items[..env_len::<H>(inp)], |before, x| {
        all(&x.refs, |n| mem::<H>(n, &x.names) || defined::<H>(n, before))
    })
}

// 2. Dependencies.

fn dep_receipts<H: Host>(h: &H, inp: &In<H>) -> bool {
    all(&inp.deps, |d| h.receipt(d))
}

fn deps_same_image<H: Host>(j: &Jr<H>, inp: &In<H>) -> bool {
    all(&inp.deps, |d| H::digest_eq(d.self_id, j.self_id))
}

fn deps_same_env<H: Host>(j: &Jr<H>, inp: &In<H>) -> bool {
    all(&inp.deps, |d| H::digest_eq(d.env, j.env))
}

fn deps_private<H: Host>(inp: &In<H>) -> bool {
    all(&inp.deps, |d| !d.is_public)
}

fn opened_on_root<H: Host>(inp: &In<H>) -> bool {
    all_below(inp.opened.len(), |i| {
        let x = &inp.items[env_len::<H>(inp) + i];
        is_read::<H>(x)
            && inp.opened[i].len() > 0
            && all(&inp.opened[i], |s| {
                let d = &inp.deps[s.dep];
                let leaf = H::hash_private_leaf(s.salt, &x.decl, &x.axioms);
                on_root::<H>(d.iface, d.size, leaf, &s.path)
            })
    })
}

/// Whether one of `sources` is dependency `dep`.
fn is_source<H: Host>(dep: usize, sources: &[Source<H::Digest>]) -> bool {
    any(sources, |s| s.dep == dep)
}

/// Whether one of the first `i` openings defines `n` and comes from dependency `dep`.
fn opened_from<H: Host>(inp: &In<H>, i: usize, dep: usize, n: &H::Name) -> bool {
    any_below(i, |k| {
        let x = &inp.items[env_len::<H>(inp) + k];
        mem::<H>(n, &x.names) && is_source::<H>(dep, &inp.opened[k])
    })
}

fn opened_closed<H: Host>(inp: &In<H>) -> bool {
    all_below(inp.opened.len(), |i| {
        let x = &inp.items[env_len::<H>(inp) + i];
        all(&x.refs, |n| {
            defined::<H>(n, &inp.items[..env_len::<H>(inp)])
                || mem::<H>(n, &x.names)
                || all(&inp.opened[i], |s| opened_from::<H>(inp, i, s.dep, n))
        })
    })
}

fn deps_used<H: Host>(inp: &In<H>) -> bool {
    all_below(inp.deps.len(), |i| any(&inp.opened, |o| is_source::<H>(i, o)))
}

// 3. Names. 4. The module's declarations.

fn own_entries<H: Host>(inp: &In<H>) -> bool {
    all_below(inp.own.len(), |i| {
        let x = &inp.items[context_len::<H>(inp) + i];
        is_read::<H>(x)
            && H::is_entry(&inp.own[i].full, &x.decl)
            && same::<H>(&H::refs(&inp.own[i].full), &inp.own[i].refs)
    })
}

fn fresh<H: Host>(inp: &In<H>) -> bool {
    all_below(inp.own.len(), |i| {
        let names = &inp.items[context_len::<H>(inp) + i].names;
        let absent = &inp.own[i].absent;
        absent.len() == names.len()
            && all_below(names.len(), |k| {
                is_absent::<H>(&inp.env, H::hash_name(&names[k]), &absent[k])
            })
    })
}

fn not_reserved<H: Host>(inp: &In<H>) -> bool {
    let reserved = H::builtin_names();
    all(&inp.items[context_len::<H>(inp)..], |x| {
        all(&x.names, |n| !mem::<H>(n, &reserved))
    })
}

/// No name is defined twice.
fn names_unique<H: Host>(inp: &In<H>) -> bool {
    all_prefix(&inp.items, |before, x| {
        all_prefix(&x.names, |done, n| {
            !mem::<H>(n, done) && !defined::<H>(n, before)
        })
    })
}

fn user_kinds<H: Host>(inp: &In<H>) -> bool {
    all(&inp.own, |d| H::is_module_kind(&d.full))
}

// 5. Kernels.

fn kernels_accept<H: Host>(j: &Jr<H>, inp: &In<H>) -> bool {
    all(&j.kernels, |k| {
        H::kernel_accepts(k, &inp.items[..context_len::<H>(inp)], &inp.own)
    })
}

/// The journal lists only kernels that every dependency lists.
fn kernels<H: Host>(j: &Jr<H>, inp: &In<H>) -> bool {
    all(&j.kernels, |k| all(&inp.deps, |d| has_kernel::<H>(k, &d.kernels)))
}

// 6. Axioms.

/// Whether one of `before` defines `n`, with axioms that are all in `axioms`.
fn axioms_cover<H: Host>(n: &H::Name, axioms: &[H::Name], before: &[It<H>]) -> bool {
    any(before, |x| mem::<H>(n, &x.names) && subset::<H>(&x.axioms, axioms))
}

/// Whether one of `before` defines a name of `refs` and has axiom `a`.
fn axiom_used<H: Host>(a: &H::Name, refs: &[H::Name], before: &[It<H>]) -> bool {
    any(before, |x| mem::<H>(a, &x.axioms) && any(refs, |n| mem::<H>(n, &x.names)))
}

fn axioms_ok<H: Host>(inp: &In<H>) -> bool {
    let allowed = H::allowed_axioms();
    all_below(inp.own.len(), |i| {
        let k = context_len::<H>(inp) + i;
        let before = &inp.items[..k];
        let axioms = &inp.items[k].axioms;
        let refs = &inp.own[i].refs;
        subset::<H>(axioms, &allowed)
            && all(refs, |n| axioms_cover::<H>(n, axioms, before))
            && all(axioms, |a| axiom_used::<H>(a, refs, before))
    })
}

// 7. Interface.

/// Whether an item of the interface defines `n`.
fn in_iface<H: Host>(inp: &In<H>, n: &H::Name) -> bool {
    any(&inp.iface, |p| mem::<H>(n, &inp.items[*p].names))
}

fn exports_in<H: Host>(inp: &In<H>) -> bool {
    all(&inp.exports, |n| {
        defined::<H>(n, &inp.items[context_len::<H>(inp)..]) && in_iface::<H>(inp, n)
    })
}

/// Each item of the interface defines an export, or a name that an item before it in
/// `cone` mentions.
fn iface_cone<H: Host>(inp: &In<H>) -> bool {
    all_prefix(&inp.cone, |before, i| {
        any(&inp.items[inp.iface[*i]].names, |n| {
            mem::<H>(n, &inp.exports)
                || any(before, |b| mem::<H>(n, &inp.items[inp.iface[*b]].refs))
        })
    }) && all_below(inp.iface.len(), |i| any(&inp.cone, |c| *c == i))
}

fn cone_closed<H: Host>(inp: &In<H>) -> bool {
    all(&inp.iface, |p| {
        all(&inp.items[*p].refs, |n| {
            in_iface::<H>(inp, n) || defined::<H>(n, &inp.items[..env_len::<H>(inp)])
        })
    })
}

pub fn public_leaf<H: Host>(x: &It<H>) -> H::Digest {
    H::hash_public_leaf(&x.decl, &x.axioms)
}

/// What public leaves are sorted by.
pub fn public_order<H: Host>(x: &It<H>) -> H::Digest {
    H::hash_name(&x.names[0])
}

/// Whether the interface with leaf hashes `leaves`, sorted by `order`, is the one that `j`
/// commits.
pub fn commits<H: Host>(j: &Jr<H>, leaves: &[H::Digest], order: &[H::Digest]) -> bool {
    j.size == leaves.len() && increasing::<H>(order) && H::digest_eq(root::<H>(leaves), j.iface)
}

fn iface<H: Host>(j: &Jr<H>, inp: &In<H>) -> bool {
    if j.is_public {
        let leaves = map(&inp.iface, |_, p| public_leaf::<H>(&inp.items[*p]));
        let order = map(&inp.iface, |_, p| public_order::<H>(&inp.items[*p]));
        commits::<H>(j, &leaves, &order)
    } else {
        let leaves = map(&inp.iface, |i, p| {
            let x = &inp.items[*p];
            H::hash_private_leaf(H::hash_leaf_salt(inp.salt, i), &x.decl, &x.axioms)
        });
        let order = map(&inp.iface, |_, p| {
            H::hash_leaf_order(inp.salt, public_order::<H>(&inp.items[*p]))
        });
        commits::<H>(j, &leaves, &order)
    }
}

// 8. Journal.

fn same_use<H: Host>(u: &Us<H>, v: &Us<H>) -> bool {
    H::digest_eq(u.iface, v.iface)
        && H::module_eq(&u.module, &v.module)
        && H::digest_eq(u.owner, v.owner)
}

/// Whether `u` is dependency `d`.
fn is_dep<H: Host>(u: &Us<H>, d: &Jr<H>) -> bool {
    H::digest_eq(u.iface, d.iface)
        && H::module_eq(&u.module, &d.module)
        && H::digest_eq(u.owner, d.owner)
}

/// Whether `u` is dependency `d`, or one of its `uses`.
fn is_from<H: Host>(u: &Us<H>, d: &Jr<H>) -> bool {
    is_dep::<H>(u, d) || any(&d.uses, |v| same_use::<H>(u, v))
}

/// Whether `uses` has `d`, unless `owner` owns it.
fn lists_dep<H: Host>(owner: H::Digest, uses: &[Us<H>], d: &Jr<H>) -> bool {
    H::digest_eq(d.owner, owner) || any(uses, |u| is_dep::<H>(u, d))
}

/// Whether `uses` has the `uses` of `d`, but for the modules of `owner`.
fn lists_uses<H: Host>(owner: H::Digest, uses: &[Us<H>], d: &Jr<H>) -> bool {
    all(&d.uses, |v| {
        H::digest_eq(v.owner, owner) || any(uses, |u| same_use::<H>(u, v))
    })
}

/// `uses` is in order, and lists the dependencies and their `uses`, but for the modules of
/// the run's owner.
fn uses<H: Host>(j: &Jr<H>, inp: &In<H>) -> bool {
    all_prefix(&j.uses, |before, u| all(before, |v| H::use_lt(v, u)))
        && all(&j.uses, |u| {
            !H::digest_eq(u.owner, j.owner) && any(&inp.deps, |d| is_from::<H>(u, d))
        })
        && all(&inp.deps, |d| lists_dep::<H>(j.owner, &j.uses, d))
        && all(&inp.deps, |d| lists_uses::<H>(j.owner, &j.uses, d))
}

// 9. Approvals.

fn dep_approvals<H: Host>(h: &H, j: &Jr<H>, inp: &In<H>) -> bool {
    all(&inp.deps, |d| {
        H::digest_eq(d.owner, j.owner) || h.approved(d.owner, Purpose::Cite, d)
    })
}

fn final_approval<H: Host>(h: &H, j: &Jr<H>) -> bool {
    !j.is_public || h.approved(j.owner, Purpose::Publish, j)
}

// The run.

/// **Whether a run with input `inp` may commit journal `j`.**
pub fn check<H: Host>(h: &H, j: &Jr<H>, inp: &In<H>) -> Result<(), Check> {
    if !shape::<H>(inp) {
        return Err(Check::Shape);
    }
    if !env_root::<H>(j, inp) {
        return Err(Check::EnvRoot);
    }
    if !env_opened::<H>(inp) {
        return Err(Check::EnvOpened);
    }
    if !env_closed::<H>(inp) {
        return Err(Check::EnvClosed);
    }
    if !dep_receipts::<H>(h, inp) {
        return Err(Check::DepReceipts);
    }
    if !deps_same_image::<H>(j, inp) {
        return Err(Check::DepsSameImage);
    }
    if !deps_same_env::<H>(j, inp) {
        return Err(Check::DepsSameEnv);
    }
    if !deps_private::<H>(inp) {
        return Err(Check::DepsPrivate);
    }
    if !opened_on_root::<H>(inp) {
        return Err(Check::OpenedOnRoot);
    }
    if !opened_closed::<H>(inp) {
        return Err(Check::OpenedClosed);
    }
    if !deps_used::<H>(inp) {
        return Err(Check::DepsUsed);
    }
    if !own_entries::<H>(inp) {
        return Err(Check::OwnEntries);
    }
    if !fresh::<H>(inp) {
        return Err(Check::Fresh);
    }
    if !not_reserved::<H>(inp) {
        return Err(Check::NotReserved);
    }
    if !names_unique::<H>(inp) {
        return Err(Check::NamesUnique);
    }
    if !user_kinds::<H>(inp) {
        return Err(Check::UserKinds);
    }
    if !kernels_accept::<H>(j, inp) {
        return Err(Check::KernelsAccept);
    }
    if !axioms_ok::<H>(inp) {
        return Err(Check::AxiomsOK);
    }
    if !exports_in::<H>(inp) {
        return Err(Check::ExportsIn);
    }
    if !iface_cone::<H>(inp) {
        return Err(Check::IfaceCone);
    }
    if !cone_closed::<H>(inp) {
        return Err(Check::ConeClosed);
    }
    if !iface::<H>(j, inp) {
        return Err(Check::Iface);
    }
    if !kernels::<H>(j, inp) {
        return Err(Check::Kernels);
    }
    if !uses::<H>(j, inp) {
        return Err(Check::Uses);
    }
    if !dep_approvals::<H>(h, j, inp) {
        return Err(Check::DepApprovals);
    }
    if !final_approval::<H>(h, j) {
        return Err(Check::FinalApproval);
    }
    if j.kernels.len() == 0 {
        return Err(Check::KernelsNonempty);
    }
    Ok(())
}
