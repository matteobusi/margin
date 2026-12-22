//! The core on a toy host: an honest module, an honest development that uses it, a
//! verifier that accepts it; and, for each check, an input that only this check refuses.
use margin_core::data::*;
use margin_core::guest::{check, Check};
use margin_core::host::Host;
use margin_core::tree;
use margin_core::verifier::{admit, verify, VCheck};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

/// A declaration: what it defines, the names its statement mentions, and those its body
/// mentions (`None`: a statement form).
#[derive(Clone, PartialEq, Hash)]
struct Decl {
    names: Vec<u32>,
    stmt: Vec<u32>,
    body: Option<Vec<u32>>,
    thm: bool,
    safe: bool,
}

impl Decl {
    fn header(&self) -> Decl {
        Decl { body: None, ..self.clone() }
    }
    fn entry(&self) -> Decl {
        if self.thm { self.header() } else { self.clone() }
    }
    fn refs(&self) -> Vec<u32> {
        [self.stmt.clone(), self.body.clone().unwrap_or_default()].concat()
    }
}

fn thm(name: u32, stmt: &[u32], proof: &[u32]) -> Decl {
    Decl { names: vec![name], stmt: stmt.into(), body: Some(proof.into()), thm: true, safe: true }
}

fn def(name: u32, stmt: &[u32], body: &[u32]) -> Decl {
    Decl { thm: false, ..thm(name, stmt, body) }
}

fn hash(x: impl Hash) -> u64 {
    let mut h = DefaultHasher::new();
    x.hash(&mut h);
    h.finish()
}

fn journal_hash(j: &Journal<u64, u32, u32>) -> u64 {
    let uses: Vec<_> = j.uses.iter().map(|u| (u.iface, u.module, u.owner)).collect();
    hash((j.self_id, &j.kernels, j.env, j.owner, uses, j.module, j.is_public, &j.note, j.iface, j.size))
}

/// What the host has seen: receipts and approvals (owner, "is a publication", journal).
/// With `any_receipt`, it takes every receipt as verified.
#[derive(Default)]
struct Toy {
    receipts: Vec<u64>,
    approvals: Vec<(u64, bool, u64)>,
    lists_signed: bool,
    any_receipt: bool,
}

/// The only allowed axiom; a name kernels compute on; a kernel that accepts nothing.
const AXIOM: u32 = 1;
const BUILTIN: u32 = 99;
const REFUSES: u32 = 9;

impl Host for Toy {
    type Name = u32;
    type Decl = Decl;
    type Digest = u64;
    type Kernel = u32;
    type Module = u32;

    fn name_eq(a: &u32, b: &u32) -> bool { a == b }
    fn name_lt(a: &u32, b: &u32) -> bool { a < b }
    fn key(d: &Decl) -> u32 { d.names[0] }
    fn names(d: &Decl) -> Vec<u32> { d.names.clone() }
    fn refs(d: &Decl) -> Vec<u32> { d.refs() }
    fn is_entry(d: &Decl, e: &Decl) -> bool { d.entry() == *e }
    fn is_statement(d: &Decl) -> bool { d.body.is_none() }
    fn is_safe(d: &Decl) -> bool { d.safe }
    fn is_module_kind(d: &Decl) -> bool { d.safe && d.body.is_some() }
    fn allowed_axioms() -> Vec<u32> { vec![AXIOM] }
    fn builtin_names() -> Vec<u32> { vec![BUILTIN] }

    fn digest_eq(a: u64, b: u64) -> bool { a == b }
    fn digest_lt(a: u64, b: u64) -> bool { a < b }
    fn hash_empty() -> u64 { hash("empty") }
    fn hash_node(a: u64, b: u64) -> u64 { hash(("node", a, b)) }
    fn hash_name(n: &u32) -> u64 { hash(("name", n)) }
    fn hash_leaf_salt(s: u64, i: usize) -> u64 { hash(("leaf salt", s, i)) }
    fn hash_leaf_order(s: u64, n: u64) -> u64 { hash(("leaf order", s, n)) }
    fn hash_private_leaf(s: u64, e: &Decl, ax: &[u32]) -> u64 { hash(("private", s, e, ax)) }
    fn hash_public_leaf(e: &Decl, ax: &[u32]) -> u64 { hash(("public", e, ax)) }
    fn hash_env_decl(d: &Decl, ax: &[u32], names: &[u32]) -> u64 {
        Self::hash_env_statement(&d.header(), hash(d), ax, names)
    }
    fn hash_env_statement(h: &Decl, full: u64, ax: &[u32], names: &[u32]) -> u64 {
        hash(("env decl", h, full, ax, names))
    }
    fn hash_env_name(n: u64, k: u64) -> u64 { hash(("env name", n, k)) }
    fn hash_env_root(d: u64, n: usize, t: u64, m: usize) -> u64 { hash(("env root", d, n, t, m)) }

    fn kernel_eq(a: &u32, b: &u32) -> bool { a == b }
    fn kernel_accepts(k: &u32, _: &[Item<u32, Decl>], _: &[Own<u32, Decl, u64>]) -> bool {
        *k != REFUSES
    }
    fn module_eq(a: &u32, b: &u32) -> bool { a == b }
    fn use_lt(a: &Use<u64, u32>, b: &Use<u64, u32>) -> bool {
        (a.iface, a.module, a.owner) < (b.iface, b.module, b.owner)
    }
    fn receipt(&self, j: &Journal<u64, u32, u32>) -> bool {
        self.any_receipt || self.receipts.contains(&journal_hash(j))
    }
    fn approved(&self, o: u64, p: Purpose, j: &Journal<u64, u32, u32>) -> bool {
        self.approvals.contains(&(o, matches!(p, Purpose::Publish), journal_hash(j)))
    }
    fn lists_signed(&self, _: u64, _: &TrustLists<u64, u32>) -> bool { self.lists_signed }
}

type J = Journal<u64, u32, u32>;
type I = Input<u32, Decl, u64, u32, u32>;

/// The audit path of leaf `i`.
fn path(l: &[u64], i: usize) -> Path<u64> {
    fn go(l: &[u64], i: usize, out: &mut Vec<u64>) {
        if l.len() > 1 {
            let k = l.len().next_power_of_two() / 2;
            if i < k {
                go(&l[..k], i, out);
                out.push(tree::root::<Toy>(&l[k..]));
            } else {
                go(&l[k..], i - k, out);
                out.push(tree::root::<Toy>(&l[..k]));
            }
        }
    }
    let mut siblings = vec![];
    go(l, i, &mut siblings);
    Path { index: i, siblings }
}

fn item(decl: Decl, axioms: &[u32]) -> Item<u32, Decl> {
    Item { names: decl.names.clone(), refs: decl.refs(), axioms: axioms.into(), decl }
}

/// The environment: axiom 1; definition 2, which uses it; theorems 3 to 6.
fn env_items() -> Vec<(Decl, Vec<u32>)> {
    let axiom = Decl { body: None, ..def(AXIOM, &[], &[]) };
    let mut l = vec![(axiom, vec![AXIOM]), (def(2, &[], &[AXIOM]), vec![AXIOM])];
    l.extend((3..7).map(|n| (thm(n, &[2], &[]), vec![AXIOM])));
    l
}

struct Env {
    leaves: Vec<u64>,
    names: Vec<u64>,
    name_leaves: Vec<u64>,
    trees: EnvTrees<u64>,
    root: u64,
}

fn env() -> Env {
    let leaves: Vec<u64> =
        env_items().iter().map(|(d, ax)| Toy::hash_env_decl(d, ax, &d.names)).collect();
    let mut names: Vec<u64> = env_items().iter().map(|(d, _)| Toy::hash_name(&d.names[0])).collect();
    names.sort();
    let name_leaves: Vec<u64> = names.iter().map(|n| Toy::hash_env_name(*n, *n)).collect();
    let trees = EnvTrees {
        decls: tree::root::<Toy>(&leaves),
        decl_count: leaves.len(),
        names: tree::root::<Toy>(&name_leaves),
        name_count: names.len(),
    };
    let root = Toy::hash_env_root(trees.decls, trees.decl_count, trees.names, trees.name_count);
    Env { leaves, names, name_leaves, trees, root }
}

fn absent(e: &Env, n: u32) -> Absence<u64> {
    let h = Toy::hash_name(&n);
    let leaf = |i: usize| NameLeaf { name: e.names[i], key: e.names[i], path: path(&e.name_leaves, i) };
    match e.names.iter().filter(|m| **m < h).count() {
        0 => Absence::BelowFirst(leaf(0)),
        i if i == e.names.len() => Absence::AboveLast(leaf(i - 1)),
        i => Absence::Between(leaf(i - 1), leaf(i)),
    }
}

/// A run: environment declarations 1, 2 (in full) and 3 (as a statement), then `opened`,
/// then `own`, each with axiom 1. The interface is the items that define `iface`, the
/// exports first.
fn run(owner: u64, module: u32, is_public: bool, deps: Vec<J>,
       opened: Vec<(Decl, Vec<Source<u64>>)>, own: Vec<Decl>, exports: &[u32], iface: &[u32]) -> (J, I) {
    let e = env();
    let salt = hash(("salt", module));
    let mut items = vec![];
    let mut env_proofs = vec![];
    for (i, (d, ax)) in env_items().into_iter().take(3).enumerate() {
        let full = if i == 2 { Some(hash(&d)) } else { None };
        env_proofs.push(EnvProof { full, path: path(&e.leaves, i) });
        items.push(item(if i == 2 { d.header() } else { d }, &ax));
    }
    let mut sources = vec![];
    for (d, s) in opened {
        items.push(item(d, &[AXIOM]));
        sources.push(s);
    }
    let mut own_proofs = vec![];
    for d in own {
        items.push(item(d.entry(), &[AXIOM]));
        let absent = d.names.iter().map(|n| absent(&e, *n)).collect();
        own_proofs.push(Own { refs: d.refs(), full: d, absent });
    }
    // The leaves, in order; and the order in which `iface` shows the cone.
    let order = |n: u32| {
        let h = Toy::hash_name(&n);
        if is_public { h } else { Toy::hash_leaf_order(salt, h) }
    };
    let mut sorted = iface.to_vec();
    sorted.sort_by_key(|n| order(*n));
    let positions: Vec<usize> = sorted.iter()
        .map(|n| items.iter().position(|x| x.names[0] == *n).unwrap()).collect();
    let cone = iface.iter().map(|n| sorted.iter().position(|m| m == n).unwrap()).collect();
    let leaves: Vec<u64> = positions.iter().enumerate().map(|(i, p)| {
        let x = &items[*p];
        if is_public { Toy::hash_public_leaf(&x.decl, &x.axioms) }
        else { Toy::hash_private_leaf(Toy::hash_leaf_salt(salt, i), &x.decl, &x.axioms) }
    }).collect();
    let mut uses: Vec<Use<u64, u32>> = deps.iter().filter(|d| d.owner != owner)
        .map(|d| Use { iface: d.iface, module: d.module, owner: d.owner }).collect();
    uses.sort_by_key(|u| (u.iface, u.module, u.owner));
    let j = Journal {
        self_id: 7, kernels: vec![5], env: e.root, owner, uses, module, is_public, note: vec![],
        iface: tree::root::<Toy>(&leaves), size: leaves.len(),
    };
    let mut inp = Input {
        env: e.trees, deps, items, index: vec![], env_proofs, opened: sources, own: own_proofs,
        exports: exports.into(), iface: positions, cone, salt,
    };
    index(&mut inp);
    (j, inp)
}

/// Make the index of the items.
fn index(inp: &mut I) {
    let items = &inp.items;
    inp.index = (0..items.len()).flat_map(|i| (0..items[i].names.len()).map(move |k| (i, k))).collect();
    inp.index.sort_by_key(|(i, k)| items[*i].names[*k]);
}

/// Owner 1's private module: definition 10, and theorem 11 about it, which it exports.
fn module() -> (Toy, J, I) {
    let own = vec![def(10, &[], &[2]), thm(11, &[10], &[3, AXIOM])];
    let (j, inp) = run(1, 1, false, vec![], vec![], own, &[11], &[11, 10]);
    (Toy::default(), j, inp)
}

/// Owner 2's public development: `own`, which uses the module of owner 1.
fn development_of(own: Decl) -> (Toy, J, I) {
    let (_, dep, dep_inp) = module();
    let leaves: Vec<u64> = dep_inp.iface.iter().enumerate().map(|(i, p)| {
        let x = &dep_inp.items[*p];
        Toy::hash_private_leaf(Toy::hash_leaf_salt(dep_inp.salt, i), &x.decl, &x.axioms)
    }).collect();
    let open = |n: u32| {
        let i = dep_inp.iface.iter().position(|p| dep_inp.items[*p].names[0] == n).unwrap();
        let salt = Toy::hash_leaf_salt(dep_inp.salt, i);
        (dep_inp.items[dep_inp.iface[i]].decl.clone(), vec![Source { dep: 0, salt, path: path(&leaves, i) }])
    };
    let opened = vec![open(10), open(11)];
    let mut h = Toy { receipts: vec![journal_hash(&dep)], ..Toy::default() };
    h.approvals.push((1, false, journal_hash(&dep)));
    let n = own.names[0];
    let (j, inp) = run(2, 2, true, vec![dep], opened, vec![own], &[n], &[n, 10]);
    h.approvals.push((2, true, journal_hash(&j)));
    (h, j, inp)
}

fn development() -> (Toy, J, I) {
    development_of(thm(20, &[10], &[11]))
}

#[test]
fn honest_runs_pass() {
    let (h, j, inp) = module();
    assert!(check(&h, &j, &inp).is_ok());
    let (h, j, inp) = development();
    assert!(check(&h, &j, &inp).is_ok());
}

/// Run the development after `change`, with a new index; the check named must refuse it.
macro_rules! refused {
    ($($check:ident: $start:expr, |$h:ident, $j:ident, $inp:ident| $change:expr;)*) => {
        #[test]
        fn each_check_refuses() {
            $({
                #[allow(unused_mut)]
                let (mut $h, mut $j, mut $inp) = $start;
                $change;
                index(&mut $inp);
                let r = check(&$h, &$j, &$inp);
                assert!(matches!(r, Err(Check::$check)), stringify!($check));
            })*
        }
    };
}

refused! {
    Shape: development(), |h, j, inp| inp.own.clear();
    Shape: development(), |h, j, inp| inp.iface[0] = 0;
    EnvRoot: development(), |h, j, inp| j.env += 1;
    EnvOpened: development(), |h, j, inp| inp.env_proofs[0].path.index = 1;
    EnvOpened: development(), |h, j, inp| inp.items[2].axioms.clear();
    EnvClosed: development(), |h, j, inp| { inp.items.swap(0, 1); inp.env_proofs.swap(0, 1) };
    DepReceipts: development(), |h, j, inp| h.receipts.clear();
    DepsSameImage: development(), |h, j, inp| { h.any_receipt = true; inp.deps[0].self_id = 8 };
    DepsSameEnv: development(), |h, j, inp| { h.any_receipt = true; inp.deps[0].env += 1 };
    DepsPrivate: development(), |h, j, inp| { h.any_receipt = true; inp.deps[0].is_public = true };
    OpenedOnRoot: development(), |h, j, inp| inp.opened[0][0].salt += 1;
    OpenedOnRoot: development(), |h, j, inp| inp.opened[0].clear();
    OpenedClosed: development(), |h, j, inp| { inp.items.swap(3, 4); inp.opened.swap(0, 1) };
    DepsUsed: development(), |h, j, inp| inp.deps.push(module().1);
    OwnEntries: development(), |h, j, inp| inp.own[0].refs.clear();
    Fresh: development(), |h, j, inp| inp.own[0].absent.clear();
    Fresh: development(), |h, j, inp| inp.own[0].absent[0] = Absence::EmptyTree;
    Fresh: development_of(thm(6, &[10], &[11])), |h, j, inp| ();
    NotReserved: development_of(thm(BUILTIN, &[10], &[11])), |h, j, inp| ();
    NamesUnique: development_of(thm(11, &[10], &[11])), |h, j, inp| ();
    UserKinds: development_of(Decl { safe: false, ..thm(20, &[10], &[11]) }), |h, j, inp| ();
    KernelsAccept: development(), |h, j, inp| j.kernels.push(REFUSES);
    AxiomsOK: development(), |h, j, inp| inp.items[5].axioms.clear();
    AxiomsOK: development(), |h, j, inp| inp.items[5].axioms.push(20);
    ExportsIn: development(), |h, j, inp| inp.exports.push(10);
    IfaceCone: development(), |h, j, inp| inp.cone.clear();
    IfaceCone: development(), |h, j, inp| inp.exports.clear();
    ConeClosed: development(), |h, j, inp| { inp.iface.retain(|p| *p == 5); inp.cone = vec![0] };
    Iface: development(), |h, j, inp| j.size += 1;
    Iface: development(), |h, j, inp| { inp.iface.swap(0, 1); inp.cone.swap(0, 1) };
    Kernels: development(), |h, j, inp| j.kernels.push(6);
    Uses: development(), |h, j, inp| j.uses.clear();
    Uses: development(), |h, j, inp| j.uses[0].owner = 3;
    DepApprovals: development(), |h, j, inp| { h.approvals.remove(0); };
    FinalApproval: development(), |h, j, inp| { h.approvals.remove(1); };
    KernelsNonempty: development(), |h, j, inp| {
        j.kernels.clear();
        h.approvals.push((2, true, journal_hash(&j)))
    };
}

/// A bad index is refused, whatever it hides.
#[test]
fn bad_indexes_are_refused() {
    let refused = |change: &dyn Fn(&mut I)| {
        let (h, j, mut inp) = development();
        change(&mut inp);
        check(&h, &j, &inp).is_err()
    };
    let n = development().2.index.len();
    for p in 0..n {
        assert!(refused(&|inp| { inp.index.remove(p); }));
        // The place of another name; and the same name as in the place before.
        assert!(refused(&|inp| inp.index[p] = inp.index[(p + 1) % n]));
        assert!(refused(&|inp| inp.index.swap(p, (p + 1) % n)));
    }
    // A name defined twice, with an index that has only one of its places, or both.
    let (h, j, inp) = development_of(thm(11, &[10], &[11]));
    let twice: Vec<usize> = (0..inp.index.len())
        .filter(|p| { let (i, k) = inp.index[*p]; inp.items[i].names[k] == 11 }).collect();
    assert_eq!(twice.len(), 2);
    for p in twice {
        let (_, _, mut inp) = development_of(thm(11, &[10], &[11]));
        inp.index.remove(p);
        assert!(check(&h, &j, &inp).is_err());
        assert!(check(&h, &j, &development_of(thm(11, &[10], &[11])).2).is_err());
    }
}

// The verifier.

fn image(image: u64) -> ImageEntry<u64, u32> {
    ImageEntry { image, kernels: vec![5], format: 1, axioms: vec![Toy::hash_name(&AXIOM)], status: Status::Accepted }
}

/// What a verifier has: the lists, its configuration, and the receipt and leaves.
fn received() -> (Toy, Policy<u64, u32>, TrustLists<u64, u32>, J, Vec<Item<u32, Decl>>) {
    let (_, j, inp) = development();
    let leaves = inp.iface.iter()
        .map(|p| item(inp.items[*p].decl.clone(), &inp.items[*p].axioms)).collect();
    let h = Toy { receipts: vec![journal_hash(&j)], lists_signed: true, ..Toy::default() };
    let v = Policy {
        list_key: 0, use_lists: true, pinned_images: vec![], pinned_envs: vec![], pairs: vec![],
        min_sequence: 3, require: vec![vec![5, 6]], env_require: vec![vec![5]], format: 1,
    };
    let env = EnvEntry { root: j.env, format: 1, checked_by: vec![5], status: Status::Accepted };
    let l = TrustLists { sequence: 3, not_after: 100, images: vec![image(7)], envs: vec![env] };
    (h, v, l, j, leaves)
}

#[test]
fn verifier_accepts() {
    let (h, v, l, j, leaves) = received();
    assert!(verify(&h, &v, 99, &l, 7, &j, &leaves).is_ok());
}

/// A pinned image needs no list, but the operator must have tested it with the
/// environment.
#[test]
fn verifier_accepts_pinned() {
    let (mut h, mut v, l, j, leaves) = received();
    h.lists_signed = false;
    v.use_lists = false;
    v.pinned_images = vec![image(7)];
    v.pinned_envs = vec![EnvEntry { root: j.env, format: 1, checked_by: vec![5], status: Status::Accepted }];
    v.pairs = vec![Pair { image: 7, env: j.env }];
    assert!(verify(&h, &v, 99, &l, 7, &j, &leaves).is_ok());
}

macro_rules! rejected {
    ($($check:ident: |$h:ident, $v:ident, $l:ident, $j:ident| $change:expr;)*) => {
        #[test]
        fn each_verifier_check_refuses() {
            $({
                #[allow(unused_mut)]
                let (mut $h, mut $v, mut $l, mut $j, _) = received();
                $change;
                let r = admit(&$h, &$v, 99, &$l, 7, &$j);
                assert!(matches!(r, Err(VCheck::$check)), stringify!($check));
            })*
        }
    };
}

rejected! {
    ConfigOK: |h, v, l, j| v.require.clear();
    ConfigOK: |h, v, l, j| v.env_require.push(vec![]);
    ListsOK: |h, v, l, j| l.images.push(image(7));
    Signed: |h, v, l, j| h.lists_signed = false;
    Recent: |h, v, l, j| v.min_sequence = 4;
    Recent: |h, v, l, j| l.not_after = 99;
    IsPublic: |h, v, l, j| j.is_public = false;
    SelfId: |h, v, l, j| j.self_id = 8;
    ReceiptOK: |h, v, l, j| h.receipts.clear();
    ImageListed: |h, v, l, j| l.images.clear();
    ImageListed: |h, v, l, j| l.images[0].status = Status::Revoked;
    ImageListed: |h, v, l, j| l.images[0].format = 2;
    ImageListed: |h, v, l, j| l.images[0].kernels.clear();
    ImageListed: |h, v, l, j| l.images[0].axioms.clear();
    // A list that nobody signed can still revoke a pinned image.
    ImageListed: |h, v, l, j| {
        v.use_lists = false;
        v.pinned_images = vec![image(7)];
        l.images[0].status = Status::Revoked
    };
    Policy: |h, v, l, j| v.require.push(vec![6]);
    EnvListed: |h, v, l, j| l.envs.clear();
    EnvListed: |h, v, l, j| l.envs[0].status = Status::Revoked;
    EnvListed: |h, v, l, j| v.env_require.push(vec![6]);
    Pairs: |h, v, l, j| v.pinned_images = vec![image(7)];
}

#[test]
fn verifier_wants_all_leaves() {
    let (h, v, l, j, mut leaves) = received();
    leaves.pop();
    assert!(matches!(verify(&h, &v, 99, &l, 7, &j, &leaves), Err(VCheck::AllLeaves)));
    let (h, v, l, j, mut leaves) = received();
    leaves.swap(0, 1);
    assert!(matches!(verify(&h, &v, 99, &l, 7, &j, &leaves), Err(VCheck::AllLeaves)));
    let (h, v, l, j, mut leaves) = received();
    leaves[0].axioms.clear();
    assert!(matches!(verify(&h, &v, 99, &l, 7, &j, &leaves), Err(VCheck::AllLeaves)));
}
