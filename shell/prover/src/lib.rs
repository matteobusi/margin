//! Builds the input of a run from Lean exports. **Nothing here is trusted**: a wrong input is
//! one that the guest refuses.
use margin_core::ce::{self, name_eq, Decl, Name, StmtKind};
use margin_core::data::*;
use margin_core::encode::{self, Digest, KernelId};
use margin_core::host::Host;
use margin_core::real::{self, approval_message, Outside, Real};
use margin_nanoda::Hint;
use margin_run::keys::{self, Signature};
use margin_run::{In, Jr, RunInput};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub mod export;
mod merkle;
pub mod table;
use export::Exported;
use merkle::Tree;

/// The functions of the real host that need only SHA-256.
pub struct Sha;
pub type H = Real<Sha>;
pub type It = Item<Name, Decl>;

impl Outside for Sha {
    fn sha256(x: &[u8]) -> Digest {
        margin_run::sha256(x)
    }
    fn kernel_accepts(_: &KernelId, _: &[It], _: &[Own<Name, Decl, Digest>]) -> bool {
        false
    }
    fn receipt(&self, _: &Digest, _: &[u8]) -> bool {
        false
    }
    fn signed(&self, _: &Digest, _: &[u8]) -> bool {
        false
    }
    fn lists_signed(&self, _: &Digest, _: &TrustLists<Digest, KernelId>) -> bool {
        false
    }
}

/// `CE(n)`: names as keys, and the order of `ax(d)`.
pub fn bytes(n: &Name) -> Vec<u8> {
    let mut out = Vec::new();
    encode::name(n, &mut out);
    out
}

/// A name from its text, split at the dots.
pub fn name(text: &str) -> Name {
    text.split('.').fold(Name::Anonymous, |p, s| Name::Str(Box::new(p), s.as_bytes().to_vec()))
}

/// `header(d)`; `entry(d)` is `d` for all but a theorem.
fn header(d: &Decl) -> Decl {
    match d {
        Decl::Thm(c, ..) => Decl::Stmt(StmtKind::Thm, c.clone()),
        Decl::Defn(c, _, _, ce::Safety::Safe) => Decl::Stmt(StmtKind::Defn, c.clone()),
        Decl::Opaque(c, _, false) => Decl::Stmt(StmtKind::Opaque, c.clone()),
        d => d.clone(),
    }
}

fn entry(d: &Decl) -> Decl {
    if let Decl::Thm(..) = d { header(d) } else { d.clone() }
}

type Axioms = BTreeMap<Vec<u8>, Name>;

/// `ax(d)`, from the axioms of what `d` mentions.
fn axioms(d: &Decl, known: &HashMap<Vec<u8>, Axioms>) -> Result<Axioms, String> {
    let mut out = Axioms::new();
    if let Decl::Axiom(c, _) = d {
        out.insert(bytes(&c.name), c.name.clone());
    }
    for n in ce::refs(d) {
        match known.get(&bytes(&n)) {
            Some(a) => out.extend(a.clone()),
            None if ce::names(d).iter().any(|m| name_eq(m, &n)) => {}
            None => return Err(format!("{} mentions a name that nothing defines: {}", show(&ce::key(d)), show(&n))),
        }
    }
    Ok(out)
}

pub fn show(n: &Name) -> String {
    match n {
        Name::Anonymous => String::new(),
        Name::Str(p, s) => format!("{}.{}", show(p), String::from_utf8_lossy(s)).trim_start_matches('.').into(),
        Name::Num(p, i) => format!("{}.{i}", show(p)),
    }
}

/// An environment: its declarations, and its two trees.
pub struct Env {
    decls: Vec<(It, Option<Hint>)>,
    /// The declaration that defines a name.
    defined: HashMap<Vec<u8>, usize>,
    axioms: HashMap<Vec<u8>, Axioms>,
    /// The leaf of each declaration.
    position: Vec<usize>,
    decl_tree: Tree,
    /// `(name hash, key hash)`, sorted.
    names: Vec<(Digest, Digest)>,
    name_tree: Tree,
}

impl Env {
    /// The environment of an export. (It takes the declarations as they are: it is for
    /// whoever lists an environment to check them.)
    pub fn new(exported: Vec<Exported>) -> Result<Env, String> {
        let mut ax: HashMap<Vec<u8>, Axioms> = HashMap::new();
        let mut defined = HashMap::new();
        let mut decls = Vec::new();
        for x in exported {
            let a = axioms(&x.decl, &ax)?;
            for n in &x.names {
                defined.insert(bytes(n), decls.len());
                ax.insert(bytes(n), a.clone());
            }
            let item = Item { refs: ce::refs(&x.decl), decl: x.decl, names: x.names, axioms: a.into_values().collect() };
            decls.push((item, x.hint));
        }
        let key = |x: &It| H::hash_name(&x.names[0]);
        let mut order: Vec<usize> = (0..decls.len()).collect();
        order.sort_by_key(|i| key(&decls[*i].0));
        let mut position = vec![0; decls.len()];
        for (p, i) in order.iter().enumerate() {
            position[*i] = p;
        }
        let leaf = |i: &usize| {
            let x = &decls[*i].0;
            H::hash_env_decl(&x.decl, &x.axioms, &x.names)
        };
        let decl_tree = Tree::new(order.iter().map(leaf).collect());
        let names = decls.iter().flat_map(|(x, _)| x.names.iter().map(move |n| (H::hash_name(n), key(x))));
        let mut names: Vec<_> = names.collect();
        names.sort();
        let name_tree = Tree::new(names.iter().map(|(n, k)| H::hash_env_name(*n, *k)).collect());
        Ok(Env { decls, defined, axioms: ax, position, decl_tree, names, name_tree })
    }

    pub fn trees(&self) -> EnvTrees<Digest> {
        EnvTrees {
            decls: self.decl_tree.root(),
            decl_count: self.decl_tree.count(),
            names: self.name_tree.root(),
            name_count: self.name_tree.count(),
        }
    }

    pub fn root(&self) -> Digest {
        let t = self.trees();
        H::hash_env_root(t.decls, t.decl_count, t.names, t.name_count)
    }

    /// The declarations, in the export's order, with their hints.
    pub fn decls(&self) -> &[(It, Option<Hint>)] {
        &self.decls
    }

    /// The declaration of `n` and all that it needs, for a kernel; with their hints.
    pub fn context(&self, n: &Name) -> (Vec<It>, Vec<Hint>) {
        let (items, hints): (Vec<_>, Vec<_>) = self.open([n.clone()]).into_iter().map(|(x, _, h)| (x, h)).unzip();
        (items, hints.into_iter().flatten().collect())
    }

    pub fn defines(&self, n: &Name) -> bool {
        self.defined.contains_key(&bytes(n))
    }

    fn absent(&self, n: &Name) -> Absence<Digest> {
        let h = H::hash_name(n);
        let leaf = |i: usize| NameLeaf { name: self.names[i].0, key: self.names[i].1, path: self.name_tree.path(i) };
        match (self.names.partition_point(|(m, _)| *m < h), self.names.len()) {
            (_, 0) => Absence::EmptyTree,
            (0, _) => Absence::BelowFirst(leaf(0)),
            (i, k) if i == k => Absence::AboveLast(leaf(k - 1)),
            (i, _) => Absence::Between(leaf(i - 1), leaf(i)),
        }
    }

    /// The openings of what `names` need: declarations in full, but theorems as statements.
    fn open(&self, names: impl IntoIterator<Item = Name>) -> Vec<(It, EnvProof<Digest>, Option<Hint>)> {
        let mut need = BTreeSet::new();
        let mut todo: Vec<Name> = names.into_iter().collect();
        while let Some(n) = todo.pop() {
            let Some(i) = self.defined.get(&bytes(&n)) else { continue };
            if !need.insert(*i) {
                continue;
            }
            todo.extend(ce::refs(&entry(&self.decls[*i].0.decl)));
            // nanoda makes the terms of a literal from these.
            let string = name_eq(&n, &name("String"));
            if string {
                todo.extend(ce::builtin_names());
            }
        }
        let open = need.into_iter().map(|i| {
            let (x, hint) = &self.decls[i];
            let decl = entry(&x.decl);
            let full = matches!(decl, Decl::Stmt(..)).then(|| real::decl_hash::<Sha>(&x.decl));
            let item = Item { refs: ce::refs(&decl), decl, names: x.names.clone(), axioms: x.axioms.clone() };
            (item, EnvProof { full, path: self.decl_tree.path(self.position[i]) }, hint.clone())
        });
        open.collect()
    }
}

/// A leaf of a module's interface, as its owner opens it.
#[derive(Clone, Serialize, Deserialize)]
pub struct Opening {
    pub item: It,
    pub hint: Option<Hint>,
    pub salt: Digest,
    pub path: Path<Digest>,
}

/// What a run gives for a later one: the journal, with openings of all its interface in
/// dependency order, and the owner's approval if the later run has another owner.
#[derive(Clone, Serialize, Deserialize)]
pub struct Module {
    pub journal: Jr,
    pub openings: Vec<Opening>,
    pub approval: Option<Signature>,
}

impl Module {
    /// Let runs of other owners build on this module.
    pub fn approve(&mut self, secret: &[u8; 32]) {
        self.approval = Some(keys::sign(secret, &approval_message::<Sha>(&Purpose::Cite, &self.journal)));
    }
}

/// What to prove.
pub struct Job<'a> {
    pub image: Digest,
    pub env: &'a Env,
    /// The module's declarations, in dependency order.
    pub own: Vec<Exported>,
    pub deps: &'a [Module],
    pub exports: Vec<Name>,
    pub secret: &'a [u8; 32],
    pub module: &'a str,
    pub note: &'a str,
    /// A final run, which publishes its interface.
    pub public: bool,
    /// New random bytes for each run.
    pub salt: Digest,
}

/// The input of a run, and what the run gives: the module; or the leaves to publish.
pub struct Built {
    pub run: RunInput,
    pub module: Module,
}

struct Known<'a> {
    item: It,
    hint: Option<Hint>,
    /// `(dependency, opening)`, for an opened declaration.
    sources: Vec<(usize, &'a Opening)>,
    full: Option<Decl>,
}

pub fn build(job: Job) -> Result<Built, String> {
    let env = job.env;
    // The dependencies' declarations that the module needs, and all that these mention.
    let mut known: Vec<Known> = Vec::new();
    let mut index: HashMap<Vec<u8>, usize> = HashMap::new();
    let mut need: BTreeSet<Vec<u8>> = job.own.iter().flat_map(|x| ce::refs(&x.decl)).map(|n| bytes(&n)).collect();
    need.extend(job.exports.iter().map(bytes));
    for (k, dep) in job.deps.iter().enumerate() {
        for o in dep.openings.iter().rev() {
            if o.item.names.iter().any(|n| need.contains(&bytes(n))) {
                need.extend(o.item.refs.iter().map(bytes));
            }
        }
        for o in dep.openings.iter().filter(|o| o.item.names.iter().any(|n| need.contains(&bytes(n)))) {
            match index.get(&bytes(&o.item.names[0])) {
                Some(i) => known[*i].sources.push((k, o)),
                None => {
                    index.extend(o.item.names.iter().map(|n| (bytes(n), known.len())));
                    known.push(Known { item: o.item.clone(), hint: o.hint.clone(), sources: vec![(k, o)], full: None });
                }
            }
        }
    }
    let opened = known.len();

    // The module's declarations.
    let mut ax: HashMap<Vec<u8>, Axioms> = HashMap::new();
    let set = |l: &[Name]| -> Axioms { l.iter().map(|n| (bytes(n), n.clone())).collect() };
    for x in &known {
        ax.extend(x.item.names.iter().map(|n| (bytes(n), set(&x.item.axioms))));
    }
    for x in &job.own {
        for n in ce::refs(&x.decl) {
            if let Some(a) = env.axioms.get(&bytes(&n)) {
                ax.insert(bytes(&n), a.clone());
            }
        }
        let a = axioms(&x.decl, &ax)?;
        ax.extend(x.names.iter().map(|n| (bytes(n), a.clone())));
        index.extend(x.names.iter().map(|n| (bytes(n), known.len())));
        let decl = entry(&x.decl);
        let item = Item { refs: ce::refs(&decl), decl, names: x.names.clone(), axioms: a.into_values().collect() };
        known.push(Known { item, hint: x.hint.clone(), sources: vec![], full: Some(x.decl.clone()) });
    }

    // The interface: the cone of the exports, in the order in which it is found.
    let mut cone = Vec::new();
    let mut todo: std::collections::VecDeque<Name> = job.exports.iter().cloned().collect();
    while let Some(n) = todo.pop_front() {
        match index.get(&bytes(&n)) {
            Some(i) if !cone.contains(i) => {
                cone.push(*i);
                todo.extend(known[*i].item.refs.iter().cloned());
            }
            Some(_) => {}
            None if env.defines(&n) => {}
            None => return Err(format!("nothing defines {}", show(&n))),
        }
    }
    let order = |i: &usize| {
        let h = H::hash_name(&known[*i].item.names[0]);
        if job.public { h } else { H::hash_leaf_order(job.salt, h) }
    };
    let mut iface = cone.clone();
    iface.sort_by_key(order);
    let salts: Vec<Digest> = (0..iface.len()).map(|p| H::hash_leaf_salt(job.salt, p)).collect();
    let leaf = |(p, i): (usize, &usize)| {
        let x = &known[*i].item;
        if job.public {
            H::hash_public_leaf(&x.decl, &x.axioms)
        } else {
            H::hash_private_leaf(salts[p], &x.decl, &x.axioms)
        }
    };
    let tree = Tree::new(iface.iter().enumerate().map(leaf).collect());
    let place = |i: &usize| iface.iter().position(|j| j == i).unwrap();
    let mut in_order = cone.clone();
    in_order.sort();
    let openings = in_order.iter().map(|i| Opening {
        item: known[*i].item.clone(),
        hint: known[*i].hint.clone(),
        salt: salts[place(i)],
        path: tree.path(place(i)),
    });
    let openings = openings.collect();

    // The environment, for all of these.
    let mentioned = known.iter().flat_map(|x| match &x.full {
        Some(d) => ce::refs(d),
        None => x.item.refs.clone(),
    });
    let env_open = env.open(mentioned);

    // The journal.
    let owner = keys::key_hash(&keys::public_key(job.secret));
    let encoded = |u: &Use<Digest, Vec<u8>>| {
        let mut out = Vec::new();
        encode::one_use(u, &mut out);
        out
    };
    let mut uses = BTreeMap::new();
    for d in job.deps {
        let this = Use { iface: d.journal.iface, module: d.journal.module.clone(), owner: d.journal.owner };
        for u in d.journal.uses.iter().cloned().chain([this]) {
            if u.owner != owner {
                uses.insert(encoded(&u), u);
            }
        }
    }
    let journal: Jr = Journal {
        self_id: job.image,
        kernels: vec![margin_nanoda::id()],
        env: env.root(),
        owner,
        uses: uses.into_values().collect(),
        module: job.module.into(),
        is_public: job.public,
        note: job.note.into(),
        iface: tree.root(),
        size: iface.len(),
    };
    let mut approvals: Vec<Signature> = job.deps.iter().filter_map(|d| d.approval.clone()).collect();
    if job.public {
        approvals.push(keys::sign(job.secret, &approval_message::<Sha>(&Purpose::Publish, &journal)));
    }

    // The input.
    let base = env_open.len();
    let mut items = Vec::new();
    let mut env_proofs = Vec::new();
    let mut hints = Vec::new();
    for (item, proof, hint) in env_open {
        items.push(item);
        env_proofs.push(proof);
        hints.extend(hint);
    }
    let sources = |x: &Known| -> Vec<Source<Digest>> {
        x.sources.iter().map(|(dep, o)| Source { dep: *dep, salt: o.salt, path: o.path.clone() }).collect()
    };
    let opened: Vec<_> = known[..opened].iter().map(sources).collect();
    let own = known.iter().filter_map(|x| {
        let full = x.full.clone()?;
        Some(Own { refs: ce::refs(&full), full, absent: x.item.names.iter().map(|n| env.absent(n)).collect() })
    });
    let own = own.collect();
    let cone = cone.iter().map(place).collect();
    for x in known {
        items.push(x.item);
        hints.extend(x.hint);
    }
    let mut index: Vec<(usize, usize)> =
        items.iter().enumerate().flat_map(|(i, x)| (0..x.names.len()).map(move |k| (i, k))).collect();
    let at = |(i, k): (usize, usize)| &items[i].names[k];
    index.sort_by(|a, b| {
        let (a, b) = (at(*a), at(*b));
        ce::name_lt(b, a).cmp(&ce::name_lt(a, b))
    });
    let input: In = Input {
        env: env.trees(),
        deps: job.deps.iter().map(|d| d.journal.clone()).collect(),
        items,
        index,
        env_proofs,
        opened,
        own,
        exports: job.exports,
        iface: iface.iter().map(|i| base + i).collect(),
        cone,
        salt: job.salt,
    };
    let module = Module { journal: journal.clone(), openings, approval: None };
    Ok(Built { run: RunInput { journal, input, hints, approvals }, module })
}
