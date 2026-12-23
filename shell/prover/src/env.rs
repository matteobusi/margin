//! Environments. A run opens only the declarations that it needs, which are in the export of the
//! module itself. So of all the others only hashes are needed: `Index`.
use crate::export::Exported;
use crate::merkle::Tree;
use crate::{bytes, entry, name, show, It, Sha, H};
use margin_core::ce::{self, name_eq, Decl, Name};
use margin_core::data::*;
use margin_core::encode::Digest;
use margin_core::host::Host;
use margin_core::real;
use margin_nanoda::Hint;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Which axioms each name needs: `ax(d)`. Few sets are different, so each is there once.
#[derive(Default)]
pub struct AxiomSets {
    sets: Vec<Vec<Name>>,
    places: HashMap<Vec<Vec<u8>>, u32>,
    of: HashMap<Digest, u32>,
}

impl AxiomSets {
    pub fn insert(&mut self, names: &[Name], axioms: &[Name]) {
        let key: BTreeMap<Vec<u8>, &Name> = axioms.iter().map(|n| (bytes(n), n)).collect();
        let place = *self.places.entry(key.keys().cloned().collect()).or_insert_with(|| {
            self.sets.push(key.into_values().cloned().collect());
            self.sets.len() as u32 - 1
        });
        self.of.extend(names.iter().map(|n| (H::hash_name(n), place)));
    }

    pub fn get(&self, n: &Name) -> Option<&[Name]> {
        self.of.get(&H::hash_name(n)).map(|i| &self.sets[*i as usize][..])
    }

    /// `ax(d)`, from the axioms of the names that `d` mentions, `refs`; sorted.
    pub fn of(&self, d: &Decl, refs: &[Name]) -> Result<Vec<Name>, String> {
        let mut out = BTreeMap::new();
        if let Decl::Axiom(c, _) = d {
            out.insert(bytes(&c.name), c.name.clone());
        }
        let mut sets = BTreeSet::new();
        for n in refs {
            match self.of.get(&H::hash_name(n)) {
                Some(i) => _ = sets.insert(*i),
                None if ce::names(d).iter().any(|m| name_eq(m, n)) => {}
                None => return Err(format!("{} mentions a name that nothing defines: {}", show(&ce::key(d)), show(n))),
            }
        }
        out.extend(sets.iter().flat_map(|i| &self.sets[*i as usize]).map(|n| (bytes(n), n.clone())));
        Ok(out.into_values().collect())
    }
}

/// The hash of a declaration's leaf, given its axioms.
fn leaf(x: &Exported, axioms: &[Name]) -> Digest {
    H::hash_env_decl(&x.decl, &axioms.to_vec(), &x.names)
}

/// The hashes of an environment: all that its root and the proofs about it need.
pub struct Index {
    /// `(name hash, key hash)`, sorted.
    names: Vec<(Digest, Digest)>,
    /// The key hash of each declaration, sorted.
    keys: Vec<Digest>,
    decl_tree: Tree,
    name_tree: Tree,
}

/// Collects an `Index`, one declaration after the other, in dependency order.
#[derive(Default)]
pub struct Indexer {
    pub axioms: AxiomSets,
    names: Vec<(Digest, Digest)>,
    leaves: Vec<(Digest, Digest)>,
}

impl Indexer {
    /// Gives `ax(d)`. (It takes `x` as it is: whoever lists an environment checks it.)
    pub fn add(&mut self, x: &Exported) -> Result<Vec<Name>, String> {
        let axioms = self.axioms.of(&x.decl, &ce::refs(&x.decl))?;
        self.axioms.insert(&x.names, &axioms);
        let key = H::hash_name(&x.names[0]);
        self.names.extend(x.names.iter().map(|n| (H::hash_name(n), key)));
        self.leaves.push((key, leaf(x, &axioms)));
        Ok(axioms)
    }

    pub fn finish(self) -> Index {
        Index::new(self.names, self.leaves)
    }
}

const MAGIC: &[u8; 16] = b"margin-env-index";

impl Index {
    fn new(mut names: Vec<(Digest, Digest)>, mut leaves: Vec<(Digest, Digest)>) -> Index {
        names.sort();
        leaves.sort_by_key(|l| l.0);
        let (keys, leaves) = leaves.into_iter().unzip();
        let name_tree = Tree::new(names.iter().map(|(n, k)| H::hash_env_name(*n, *k)).collect());
        Index { names, keys, decl_tree: Tree::new(leaves), name_tree }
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

    /// The key hash of the declaration that defines `n`.
    fn key(&self, n: &Name) -> Option<&Digest> {
        let h = H::hash_name(n);
        self.names.binary_search_by_key(&h, |x| x.0).ok().map(|i| &self.names[i].1)
    }

    pub fn defines(&self, n: &Name) -> bool {
        self.key(n).is_some()
    }

    fn position(&self, key: &Name) -> Option<usize> {
        self.keys.binary_search(&H::hash_name(key)).ok()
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

    /// A file: the counts; each name's hash and the place of its declaration; each declaration's
    /// key hash and leaf hash. Whoever reads it compares its root.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        for n in [self.names.len(), self.keys.len()] {
            out.extend((n as u32).to_le_bytes());
        }
        for (n, k) in &self.names {
            out.extend(n);
            let place = self.keys.binary_search(k).expect("a name of a declaration");
            out.extend((place as u32).to_le_bytes());
        }
        for (i, k) in self.keys.iter().enumerate() {
            out.extend(k);
            out.extend(self.decl_tree.leaf(i));
        }
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Index, String> {
        let bad = || "not the index of an environment, or a part of one".to_string();
        let number = |b: &[u8]| u32::from_le_bytes(b.try_into().expect("four bytes")) as usize;
        let digest = |b: &[u8]| -> Digest { b.try_into().expect("32 bytes") };
        let b = b.strip_prefix(MAGIC).filter(|b| b.len() >= 8).ok_or_else(bad)?;
        let (counts, b) = b.split_at(8);
        let (names, keys) = (number(&counts[..4]), number(&counts[4..]));
        if b.len() != names * 36 + keys * 64 {
            return Err(bad());
        }
        let (b_names, b_keys) = b.split_at(names * 36);
        let leaves: Vec<_> = b_keys.chunks(64).map(|x| (digest(&x[..32]), digest(&x[32..]))).collect();
        let name = |x: &[u8]| Ok((digest(&x[..32]), leaves.get(number(&x[32..])).ok_or_else(bad)?.0));
        let names = b_names.chunks(36).map(name).collect::<Result<Vec<_>, String>>()?;
        Ok(Index::new(names, leaves))
    }
}

/// An environment, with those of its declarations that a run may open.
pub struct Env {
    index: Index,
    decls: Vec<(It, Option<Hint>)>,
    /// The declaration that defines a name.
    defined: HashMap<Digest, usize>,
    pub axioms: AxiomSets,
}

impl Env {
    /// The environment of an export.
    pub fn new(exported: Vec<Exported>) -> Result<Env, String> {
        let mut all = Indexer::default();
        for x in &exported {
            all.add(x)?;
        }
        Ok(Env::split(all.finish(), exported)?.0)
    }

    /// The export of a module: the declarations of the environment `index`, which must be the
    /// same there; and the others, which are the module's own.
    pub fn split(index: Index, exported: Vec<Exported>) -> Result<(Env, Vec<Exported>), String> {
        let mut env = Env { index, decls: vec![], defined: HashMap::new(), axioms: AxiomSets::default() };
        let mut own = Vec::new();
        for x in exported {
            if !x.names.iter().any(|n| env.index.defines(n)) {
                own.push(x);
                continue;
            }
            let refs = ce::refs(&x.decl);
            let axioms = env.axioms.of(&x.decl, &refs).map_err(|e| format!("the environment: {e}"))?;
            let at = env.index.position(&x.names[0]);
            if at.is_none_or(|i| *env.index.decl_tree.leaf(i) != leaf(&x, &axioms)) {
                return Err(format!("{} is not as in the environment, which has another declaration of that name", show(&x.names[0])));
            }
            env.axioms.insert(&x.names, &axioms);
            env.defined.extend(x.names.iter().map(|n| (H::hash_name(n), env.decls.len())));
            env.decls.push((Item { refs, decl: x.decl, names: x.names, axioms }, x.hint));
        }
        Ok((env, own))
    }

    pub fn trees(&self) -> EnvTrees<Digest> {
        self.index.trees()
    }

    pub fn root(&self) -> Digest {
        self.index.root()
    }

    pub fn defines(&self, n: &Name) -> bool {
        self.index.defines(n)
    }

    pub(crate) fn absent(&self, n: &Name) -> Absence<Digest> {
        self.index.absent(n)
    }

    /// The openings of what `names` need: declarations in full, but theorems as statements.
    pub(crate) fn open(&self, names: impl IntoIterator<Item = Name>) -> Result<Vec<Opened>, String> {
        let mut need = BTreeSet::new();
        let mut todo: Vec<Name> = names.into_iter().collect();
        while let Some(n) = todo.pop() {
            let Some(i) = self.defined.get(&H::hash_name(&n)) else {
                if self.defines(&n) {
                    return Err(format!("the export does not have {}", show(&n)));
                }
                continue;
            };
            if !need.insert(*i) {
                continue;
            }
            todo.extend(ce::refs(&entry(&self.decls[*i].0.decl)));
            // nanoda makes the terms of a literal from these.
            if name_eq(&n, &name("String")) {
                todo.extend(ce::builtin_names());
            }
        }
        let open = need.into_iter().map(|i| {
            let (x, hint) = &self.decls[i];
            let decl = entry(&x.decl);
            let full = matches!(decl, Decl::Stmt(..)).then(|| real::decl_hash::<Sha>(&x.decl));
            let item = Item { refs: ce::refs(&decl), decl, names: x.names.clone(), axioms: x.axioms.clone() };
            let at = self.index.position(&x.names[0]).expect("`split` found it");
            (item, EnvProof { full, path: self.index.decl_tree.path(at) }, hint.clone())
        });
        Ok(open.collect())
    }
}

type Opened = (It, EnvProof<Digest>, Option<Hint>);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::export::read;

    /// `Demo.lean` as an environment and a module: the export has both, and the index only one.
    #[test]
    fn a_module_over_an_index() {
        let all = read(&include_bytes!("../tests/demo.ndjson")[..]).unwrap();
        let mine = |x: &Exported| ["secret_helper", "double", "double_comm", "bad_claim"].contains(&show(&x.names[0]).as_str());
        let mut index = Indexer::default();
        for x in all.iter().filter(|x| !mine(x)) {
            index.add(x).unwrap();
        }
        let index = index.finish();
        let (root, file) = (index.root(), index.to_bytes());
        let again = || Index::from_bytes(&file).unwrap();
        assert_eq!(again().root(), root);

        let (env, own) = Env::split(again(), all.clone()).unwrap();
        assert_eq!((env.root(), own.len()), (root, all.iter().filter(|x| mine(x)).count()));
        // What the export lacks is an error, not an absence.
        let (env, _) = Env::split(again(), vec![]).unwrap();
        assert!(env.open([name("Nat")]).err().unwrap().contains("does not have Nat"));

        // A declaration of the environment that is another in the project.
        let mut other = all.clone();
        let i = other.iter().position(|x| !mine(x) && matches!(x.decl, Decl::Thm(..))).unwrap();
        let Decl::Thm(c, _) = other[i].decl.clone() else { unreachable!() };
        other[i].decl = Decl::Thm(c.clone(), c.ty);
        assert!(Env::split(again(), other).err().unwrap().contains("is not as in the environment"));

        // Other files: each byte counts, and none is too much for the reader.
        for bad in [&file[1..], &file[..file.len() - 1], &file[..20], &[]] {
            assert!(Index::from_bytes(bad).is_err());
        }
        for i in (24..file.len()).step_by(997) {
            let mut bad = file.clone();
            bad[i] ^= 1;
            assert!(Index::from_bytes(&bad).map_or(true, |x| x.root() != root), "byte {i}");
        }
    }
}
