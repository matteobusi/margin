//! What the core needs from outside: the whole boundary.
use crate::data::{Item, Journal, Own, Purpose, TrustLists, Use};
use alloc::vec::Vec;

/// The syntax of declarations, the hashes, the kernels, and what the zkVM and the
/// signature scheme say.
pub trait Host: Sized {
    /// A name of a declaration.
    type Name;
    /// A declaration, in full or as a statement form.
    type Decl;
    /// A hash value. Image IDs and owner IDs are hash values too.
    type Digest: Copy;
    /// A kernel ID.
    type Kernel;
    /// A module ID.
    type Module;

    // Syntax.
    fn name_eq(a: &Self::Name, b: &Self::Name) -> bool;
    /// The order of `Input::index`. Nothing is assumed of it: another order only makes the
    /// guest refuse.
    fn name_lt(a: &Self::Name, b: &Self::Name) -> bool;
    /// `key(d)`.
    fn key(d: &Self::Decl) -> Self::Name;
    /// `names(d)`, the key first.
    fn names(d: &Self::Decl) -> Vec<Self::Name>;
    /// `refs(d)`.
    fn refs(d: &Self::Decl) -> Vec<Self::Name>;
    /// Whether `e` is `entry(d)`: a theorem's statement form, anything else itself.
    fn is_entry(d: &Self::Decl, e: &Self::Decl) -> bool;
    /// Whether `d` is a statement form.
    fn is_statement(d: &Self::Decl) -> bool;
    fn is_safe(d: &Self::Decl) -> bool;
    /// `userKinds`: whether a module may declare `d`.
    fn is_module_kind(d: &Self::Decl) -> bool;
    /// `Ax`, the allowed axioms.
    fn allowed_axioms() -> Vec<Self::Name>;
    /// The built-in names of the image's kernels.
    fn builtin_names() -> Vec<Self::Name>;

    // Hashes, each with its own domain.
    fn digest_eq(a: Self::Digest, b: Self::Digest) -> bool;
    fn digest_lt(a: Self::Digest, b: Self::Digest) -> bool;
    fn hash_empty() -> Self::Digest;
    fn hash_node(a: Self::Digest, b: Self::Digest) -> Self::Digest;
    fn hash_name(n: &Self::Name) -> Self::Digest;
    fn hash_leaf_salt(salt: Self::Digest, i: usize) -> Self::Digest;
    fn hash_leaf_order(salt: Self::Digest, name: Self::Digest) -> Self::Digest;
    fn hash_private_leaf(salt: Self::Digest, e: &Self::Decl, ax: &[Self::Name]) -> Self::Digest;
    fn hash_public_leaf(e: &Self::Decl, ax: &[Self::Name]) -> Self::Digest;
    /// The leaf of environment declaration `d`, given in full.
    fn hash_env_decl(d: &Self::Decl, ax: &[Self::Name], names: &[Self::Name]) -> Self::Digest;
    /// The same leaf, from `header(d)` and the hash of `d`.
    fn hash_env_statement(
        header: &Self::Decl,
        full: Self::Digest,
        ax: &[Self::Name],
        names: &[Self::Name],
    ) -> Self::Digest;
    fn hash_env_name(name: Self::Digest, key: Self::Digest) -> Self::Digest;
    fn hash_env_root(
        decls: Self::Digest,
        decl_count: usize,
        names: Self::Digest,
        name_count: usize,
    ) -> Self::Digest;

    // Kernels.
    fn kernel_eq(a: &Self::Kernel, b: &Self::Kernel) -> bool;
    /// Whether kernel `k` accepts the declarations `own`, added in order after `context`.
    fn kernel_accepts(
        k: &Self::Kernel,
        context: &[Item<Self::Name, Self::Decl>],
        own: &[Own<Self::Name, Self::Decl, Self::Digest>],
    ) -> bool;

    // Journals.
    fn module_eq(a: &Self::Module, b: &Self::Module) -> bool;
    /// The order of `uses` in a journal.
    fn use_lt(a: &Use<Self::Digest, Self::Module>, b: &Use<Self::Digest, Self::Module>) -> bool;
    /// Whether a receipt of image `j.self_id` with journal `j` was verified.
    fn receipt(&self, j: &Journal<Self::Digest, Self::Kernel, Self::Module>) -> bool;
    /// Whether `owner` signed the approval of `j` for `purpose`.
    fn approved(
        &self,
        owner: Self::Digest,
        purpose: Purpose,
        j: &Journal<Self::Digest, Self::Kernel, Self::Module>,
    ) -> bool;
    /// Whether `key` signed the trust lists `l`.
    fn lists_signed(&self, key: Self::Digest, l: &TrustLists<Self::Digest, Self::Kernel>) -> bool;
}
