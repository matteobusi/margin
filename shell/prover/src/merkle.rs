//! Audit paths (RFC 9162), for the trees that `margin_core::tree` checks.
use crate::H;
use margin_core::data::Path;
use margin_core::encode::Digest;
use margin_core::host::Host;
use margin_core::tree::root;

pub struct Tree {
    /// The hashes of each level, from the leaves up. The last one of an odd level moves up.
    levels: Vec<Vec<Digest>>,
}

impl Tree {
    pub fn new(leaves: Vec<Digest>) -> Tree {
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let up = levels.last().unwrap().chunks(2);
            let up = up.map(|c| if c.len() == 2 { H::hash_node(c[0], c[1]) } else { c[0] }).collect();
            levels.push(up);
        }
        Tree { levels }
    }

    pub fn count(&self) -> usize {
        self.levels[0].len()
    }

    pub fn leaf(&self, i: usize) -> &Digest {
        &self.levels[0][i]
    }

    pub fn root(&self) -> Digest {
        self.levels.last().unwrap().first().copied().unwrap_or_else(|| root::<H>(&[]))
    }

    pub fn path(&self, index: usize) -> Path<Digest> {
        let siblings = self.levels.iter().enumerate().filter_map(|(k, l)| l.get((index >> k) ^ 1).copied());
        Path { index, siblings: siblings.collect() }
    }
}

#[test]
fn trees_agree() {
    for n in 0..40usize {
        let leaves: Vec<_> = (0..n).map(|i| margin_run::sha256(&[i as u8])).collect();
        let tree = Tree::new(leaves.clone());
        assert_eq!(tree.root(), root::<H>(&leaves));
        for (i, leaf) in leaves.iter().enumerate() {
            assert!(margin_core::tree::on_root::<H>(tree.root(), n, *leaf, &tree.path(i)));
        }
    }
}
