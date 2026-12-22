//! The data the core reads. `N`: names, `T`: declarations, `D`: digests, `K`: kernel IDs,
//! `M`: module IDs.
use alloc::vec::Vec;

/// `(iface_root, module, owner)` of a module of another owner.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Use<D, M> {
    pub iface: D,
    pub module: M,
    pub owner: D,
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Journal<D, K, M> {
    pub self_id: D,
    pub kernels: Vec<K>,
    pub env: D,
    pub owner: D,
    pub uses: Vec<Use<D, M>>,
    pub module: M,
    pub is_public: bool,
    pub note: Vec<u8>,
    pub iface: D,
    pub size: usize,
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Purpose {
    Publish,
    Cite,
}

/// A declaration, with the names it defines (the key first), the names it mentions, and
/// its axioms, `ax(d)`. In an interface, `decl` is `entry(d)`.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Item<N, T> {
    pub decl: T,
    pub names: Vec<N>,
    pub refs: Vec<N>,
    pub axioms: Vec<N>,
}

/// An audit path (RFC 9162): the leaf's index, and the siblings from the leaf up.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Path<D> {
    pub index: usize,
    pub siblings: Vec<D>,
}

/// Why an environment declaration is one: its path; and, if the run has it as a statement
/// form only, the hash of the full declaration.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct EnvProof<D> {
    pub full: Option<D>,
    pub path: Path<D>,
}

/// Where an opened declaration comes from: `deps[dep]`, its leaf's salt and path.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Source<D> {
    pub dep: usize,
    pub salt: D,
    pub path: Path<D>,
}

/// A leaf of the environment's name tree.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct NameLeaf<D> {
    pub name: D,
    pub key: D,
    pub path: Path<D>,
}

/// An absence proof: the neighbours of a name hash in the name tree.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Absence<D> {
    Between(NameLeaf<D>, NameLeaf<D>),
    BelowFirst(NameLeaf<D>),
    AboveLast(NameLeaf<D>),
    EmptyTree,
}

/// A declaration of the module: in full, with the names it mentions; and an absence proof
/// for each name it defines, in order.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Own<N, T, D> {
    pub full: T,
    pub refs: Vec<N>,
    pub absent: Vec<Absence<D>>,
}

/// The two trees that an environment root commits.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct EnvTrees<D> {
    pub decls: D,
    pub decl_count: usize,
    pub names: D,
    pub name_count: usize,
}

/// The private input of a run.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Input<N, T, D, K, M> {
    pub env: EnvTrees<D>,
    pub deps: Vec<Journal<D, K, M>>,
    /// Every declaration of the run: one for each of `env_proofs`, then one for each of
    /// `opened`, then one for each of `own`. Those of `own` are entries.
    pub items: Vec<Item<N, T>>,
    /// Where each name is defined, sorted by name: `(i, k)` is for `items[i].names[k]`.
    pub index: Vec<(usize, usize)>,
    pub env_proofs: Vec<EnvProof<D>>,
    /// The sources of each opened declaration.
    pub opened: Vec<Vec<Source<D>>>,
    pub own: Vec<Own<N, T, D>>,
    pub exports: Vec<N>,
    /// The interface, in the order of its leaves: positions in `items`.
    pub iface: Vec<usize>,
    /// Positions in `iface`, each after one that shows that it is in the cone.
    pub cone: Vec<usize>,
    pub salt: D,
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Status {
    Accepted,
    Superseded,
    Revoked,
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct ImageEntry<D, K> {
    pub image: D,
    pub kernels: Vec<K>,
    pub format: u32,
    pub axioms: Vec<D>,
    pub status: Status,
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct EnvEntry<D, K> {
    pub root: D,
    pub format: u32,
    pub checked_by: Vec<K>,
    pub status: Status,
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct TrustLists<D, K> {
    pub sequence: u64,
    pub not_after: u64,
    pub images: Vec<ImageEntry<D, K>>,
    pub envs: Vec<EnvEntry<D, K>>,
}

/// An image and an environment that the operator tested together (nested blocks, A6).
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Pair<D> {
    pub image: D,
    pub env: D,
}

/// A verifier's configuration.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Policy<D, K> {
    pub list_key: D,
    pub use_lists: bool,
    pub pinned_images: Vec<ImageEntry<D, K>>,
    pub pinned_envs: Vec<EnvEntry<D, K>>,
    pub pairs: Vec<Pair<D>>,
    pub min_sequence: u64,
    pub require: Vec<Vec<K>>,
    pub env_require: Vec<Vec<K>>,
    pub format: u32,
}
