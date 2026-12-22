//! The host of the real guest and verifier: `Real<O>`.
//!
//! It computes the syntax, the encodings and the hash inputs itself. From outside it needs
//! only what [`Outside`] names: SHA-256, the kernels, and what was verified.
use crate::ce::{self, bytes_eq, Decl, Name};
use crate::data::{Item, Journal, Own, Purpose, TrustLists, Use};
use crate::encode::{self, Digest, KernelId};
use crate::host::Host;
use alloc::vec::Vec;

pub type Module = Vec<u8>;

/// What the real host does not compute itself.
pub trait Outside: Sized {
    fn sha256(input: &[u8]) -> Digest;
    /// Whether kernel `k` accepts the declarations `own`, added in order after `context`.
    fn kernel_accepts(
        k: &KernelId,
        context: &[Item<Name, Decl>],
        own: &[Own<Name, Decl, Digest>],
    ) -> bool;
    /// Whether a receipt of `image` with the bytes `journal` was verified.
    fn receipt(&self, image: &Digest, journal: &[u8]) -> bool;
    /// Whether the key whose hash is `owner` signed `message`.
    fn signed(&self, owner: &Digest, message: &[u8]) -> bool;
    /// Whether the key whose hash is `key` signed the files that `l` was read from.
    fn lists_signed(&self, key: &Digest, l: &TrustLists<Digest, KernelId>) -> bool;
}

pub struct Real<O> {
    pub outside: O,
}

/// The start of a hash input: its domain.
fn domain(dom: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    encode::bytes(dom, &mut out);
    out
}

pub fn name_hash<O: Outside>(n: &Name) -> Digest {
    let mut x = domain(b"ce1/name");
    encode::name(n, &mut x);
    O::sha256(&x)
}

pub fn decl_hash<O: Outside>(d: &Decl) -> Digest {
    let mut x = domain(b"ce1/decl");
    encode::decl(d, &mut x);
    O::sha256(&x)
}

pub fn header_hash<O: Outside>(d: &Decl) -> Digest {
    let mut x = domain(b"ce1/decl");
    encode::header(d, &mut x);
    O::sha256(&x)
}

pub fn axioms_hash<O: Outside>(l: &[Name]) -> Digest {
    let mut x = domain(b"ce1/axioms");
    encode::names(l, &mut x);
    O::sha256(&x)
}

pub fn names_hash<O: Outside>(l: &[Name]) -> Digest {
    let mut x = domain(b"ce1/names");
    encode::names(l, &mut x);
    O::sha256(&x)
}

/// The leaf of an environment declaration, from the hashes of its parts.
fn env_leaf<O: Outside>(key: Digest, header: Digest, full: Digest, ax: Digest, names: Digest) -> Digest {
    let mut x = domain(b"ce1/leaf/env-decl");
    encode::digest(&key, &mut x);
    encode::digest(&header, &mut x);
    encode::digest(&full, &mut x);
    encode::digest(&ax, &mut x);
    encode::digest(&names, &mut x);
    O::sha256(&x)
}

pub fn journal_hash<O: Outside>(j: &Journal<Digest, KernelId, Module>) -> Digest {
    let mut x = domain(b"ce1/journal");
    encode::journal(j, &mut x);
    O::sha256(&x)
}

/// What an owner signs to approve `j` for `purpose`.
pub fn approval_message<O: Outside>(
    purpose: &Purpose,
    j: &Journal<Digest, KernelId, Module>,
) -> Vec<u8> {
    let mut x = match purpose {
        Purpose::Publish => domain(b"ce1/publish/v1"),
        Purpose::Cite => domain(b"ce1/cite/v1"),
    };
    encode::digest(&journal_hash::<O>(j), &mut x);
    x
}

/// Whether `a` comes before `b`: byte by byte, a proper prefix first.
pub fn bytes_lt(a: &[u8], b: &[u8]) -> bool {
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
        i += 1;
    }
    a.len() < b.len()
}

impl<O: Outside> Host for Real<O> {
    type Name = Name;
    type Decl = Decl;
    type Digest = Digest;
    type Kernel = KernelId;
    type Module = Module;

    fn name_eq(a: &Name, b: &Name) -> bool {
        ce::name_eq(a, b)
    }
    fn key(d: &Decl) -> Name {
        ce::key(d)
    }
    fn names(d: &Decl) -> Vec<Name> {
        ce::names(d)
    }
    fn refs(d: &Decl) -> Vec<Name> {
        ce::refs(d)
    }
    fn is_entry(d: &Decl, e: &Decl) -> bool {
        let mut x = Vec::new();
        encode::entry(d, &mut x);
        let mut y = Vec::new();
        encode::decl(e, &mut y);
        bytes_eq(&x, &y)
    }
    fn is_statement(d: &Decl) -> bool {
        ce::is_statement(d)
    }
    fn is_safe(d: &Decl) -> bool {
        ce::is_safe(d)
    }
    fn is_module_kind(d: &Decl) -> bool {
        ce::is_module_kind(d)
    }
    fn allowed_axioms() -> Vec<Name> {
        ce::allowed_axioms()
    }
    fn builtin_names() -> Vec<Name> {
        ce::builtin_names()
    }

    fn digest_eq(a: Digest, b: Digest) -> bool {
        bytes_eq(&a, &b)
    }
    fn digest_lt(a: Digest, b: Digest) -> bool {
        bytes_lt(&a, &b)
    }
    fn hash_empty() -> Digest {
        O::sha256(&domain(b"ce1/empty"))
    }
    fn hash_node(a: Digest, b: Digest) -> Digest {
        let mut x = domain(b"ce1/node");
        encode::digest(&a, &mut x);
        encode::digest(&b, &mut x);
        O::sha256(&x)
    }
    fn hash_name(n: &Name) -> Digest {
        name_hash::<O>(n)
    }
    fn hash_leaf_salt(salt: Digest, i: usize) -> Digest {
        let i = i as u64;
        assert!(i < 4294967296);
        let mut x = domain(b"ce1/leaf-salt");
        encode::digest(&salt, &mut x);
        encode::u32_le(i as u32, &mut x);
        O::sha256(&x)
    }
    fn hash_leaf_order(salt: Digest, name: Digest) -> Digest {
        let mut x = domain(b"ce1/leaf-order");
        encode::digest(&salt, &mut x);
        encode::digest(&name, &mut x);
        O::sha256(&x)
    }
    fn hash_private_leaf(salt: Digest, e: &Decl, ax: &[Name]) -> Digest {
        let mut x = domain(b"ce1/leaf/private");
        encode::digest(&salt, &mut x);
        encode::digest(&name_hash::<O>(&ce::key(e)), &mut x);
        encode::digest(&decl_hash::<O>(e), &mut x);
        encode::digest(&axioms_hash::<O>(ax), &mut x);
        O::sha256(&x)
    }
    fn hash_public_leaf(e: &Decl, ax: &[Name]) -> Digest {
        let mut x = domain(b"ce1/leaf/public");
        encode::digest(&name_hash::<O>(&ce::key(e)), &mut x);
        encode::digest(&decl_hash::<O>(e), &mut x);
        encode::digest(&axioms_hash::<O>(ax), &mut x);
        O::sha256(&x)
    }
    fn hash_env_decl(d: &Decl, ax: &[Name], names: &[Name]) -> Digest {
        env_leaf::<O>(
            name_hash::<O>(&ce::key(d)),
            header_hash::<O>(d),
            decl_hash::<O>(d),
            axioms_hash::<O>(ax),
            names_hash::<O>(names),
        )
    }
    fn hash_env_statement(header: &Decl, full: Digest, ax: &[Name], names: &[Name]) -> Digest {
        env_leaf::<O>(
            name_hash::<O>(&ce::key(header)),
            decl_hash::<O>(header),
            full,
            axioms_hash::<O>(ax),
            names_hash::<O>(names),
        )
    }
    fn hash_env_name(name: Digest, key: Digest) -> Digest {
        let mut x = domain(b"ce1/leaf/env-name");
        encode::digest(&name, &mut x);
        encode::digest(&key, &mut x);
        O::sha256(&x)
    }
    fn hash_env_root(decls: Digest, decl_count: usize, names: Digest, name_count: usize) -> Digest {
        let mut x = domain(b"ce1/env-root");
        encode::digest(&decls, &mut x);
        encode::uvar(decl_count as u64, &mut x);
        encode::digest(&names, &mut x);
        encode::uvar(name_count as u64, &mut x);
        O::sha256(&x)
    }

    fn kernel_eq(a: &KernelId, b: &KernelId) -> bool {
        let mut x = Vec::new();
        encode::kernel_id(a, &mut x);
        let mut y = Vec::new();
        encode::kernel_id(b, &mut y);
        bytes_eq(&x, &y)
    }
    fn kernel_accepts(
        k: &KernelId,
        context: &[Item<Name, Decl>],
        own: &[Own<Name, Decl, Digest>],
    ) -> bool {
        O::kernel_accepts(k, context, own)
    }

    fn module_eq(a: &Module, b: &Module) -> bool {
        bytes_eq(a, b)
    }
    fn use_lt(a: &Use<Digest, Module>, b: &Use<Digest, Module>) -> bool {
        let mut x = Vec::new();
        encode::one_use(a, &mut x);
        let mut y = Vec::new();
        encode::one_use(b, &mut y);
        bytes_lt(&x, &y)
    }
    fn receipt(&self, j: &Journal<Digest, KernelId, Module>) -> bool {
        let mut x = Vec::new();
        encode::journal(j, &mut x);
        self.outside.receipt(&j.self_id, &x)
    }
    fn approved(&self, owner: Digest, purpose: Purpose, j: &Journal<Digest, KernelId, Module>) -> bool {
        self.outside.signed(&owner, &approval_message::<O>(&purpose, j))
    }
    fn lists_signed(&self, key: Digest, l: &TrustLists<Digest, KernelId>) -> bool {
        self.outside.lists_signed(&key, l)
    }
}
