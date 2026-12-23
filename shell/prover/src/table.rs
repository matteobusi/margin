//! The table of a term (`core/src/table.rs`), made without writing the term as a tree.
use margin_core::ce::{Expr, Node};
use margin_core::encode;
use std::collections::HashMap;

/// Many terms that share nodes: each distinct node once. The children of a node are places
/// in the pool, before the node.
#[derive(Default)]
pub struct Pool {
    nodes: Vec<Node>,
    heights: Vec<u32>,
    /// By the first half of the SHA-256 of the node's bytes: a pool can have 10^8 nodes.
    places: HashMap<[u8; 16], u32>,
}

fn bytes(n: &Node) -> Vec<u8> {
    let mut out = Vec::new();
    encode::node(n, &mut out);
    out
}

/// `n`, with other places for its children.
fn moved(n: &Node, mut to: impl FnMut(u32) -> u32) -> Node {
    let mut n = n.clone();
    match &mut n {
        Node::App(a, b) | Node::Lam(a, b) | Node::Forall(a, b) => (*a, *b) = (to(*a), to(*b)),
        Node::Let(a, b, c, _) => (*a, *b, *c) = (to(*a), to(*b), to(*c)),
        Node::Proj(_, _, a) => *a = to(*a),
        Node::BVar(_) | Node::Sort(_) | Node::Const(..) | Node::Lit(_) => {}
    }
    n
}

fn children(n: &Node) -> Vec<u32> {
    match n {
        Node::App(a, b) | Node::Lam(a, b) | Node::Forall(a, b) => vec![*a, *b],
        Node::Let(a, b, c, _) => vec![*a, *b, *c],
        Node::Proj(_, _, a) => vec![*a],
        Node::BVar(_) | Node::Sort(_) | Node::Const(..) | Node::Lit(_) => vec![],
    }
}

impl Pool {
    /// The place of `n`, whose children are places in the pool.
    pub fn add(&mut self, n: Node) -> u32 {
        let next = u32::try_from(self.nodes.len()).expect("too many nodes");
        let hash = margin_run::sha256(&bytes(&n));
        let place = *self.places.entry(hash[..16].try_into().expect("16 bytes")).or_insert(next);
        if place == next {
            self.heights.push(children(&n).iter().map(|c| self.heights[*c as usize] + 1).max().unwrap_or(0));
            self.nodes.push(n);
        }
        place
    }

    /// The table of the term at `root`: its nodes by height, then by bytes.
    pub fn table(&self, root: u32) -> Expr {
        let mut levels: Vec<Vec<u32>> = vec![vec![]; self.heights[root as usize] as usize + 1];
        // The place in the table of each node of the term.
        let mut to: HashMap<u32, u32> = HashMap::from([(root, 0)]);
        let mut todo = vec![root];
        while let Some(i) = todo.pop() {
            levels[self.heights[i as usize] as usize].push(i);
            todo.extend(children(&self.nodes[i as usize]).into_iter().filter(|c| to.insert(*c, 0).is_none()));
        }
        let mut nodes = Vec::with_capacity(to.len());
        for level in levels {
            // The children are lower: they have their places already.
            let mut level: Vec<_> = level.into_iter().map(|i| (i, moved(&self.nodes[i as usize], |c| to[&c]))).collect();
            level.sort_by_cached_key(|(_, n)| bytes(n));
            for (i, n) in level {
                to.insert(i, nodes.len() as u32);
                nodes.push(n);
            }
        }
        Expr { nodes }
    }
}
