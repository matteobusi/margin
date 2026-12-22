//! The table of a term (`model/MarginModel/Concrete/Formats/Draft/Table.lean`).
//!
//! A term has many tables. `expr_ok` accepts exactly one: children come earlier; the nodes
//! strictly increase, by height, then by bytes; every node but the last is a child. So equal
//! terms have equal bytes, and equal hashes. Each node is compared only with the one before.
use crate::ce::{bytes_lt, Ctor, Decl, Expr, IndType, Node};
use crate::encode;
use alloc::vec::Vec;

fn children(n: &Node) -> Vec<u32> {
    let mut out = Vec::new();
    match n {
        Node::App(a, b) => {
            out.push(*a);
            out.push(*b);
        }
        Node::Lam(a, b) => {
            out.push(*a);
            out.push(*b);
        }
        Node::Forall(a, b) => {
            out.push(*a);
            out.push(*b);
        }
        Node::Let(a, b, c, _) => {
            out.push(*a);
            out.push(*b);
            out.push(*c);
        }
        Node::Proj(_, _, a) => out.push(*a),
        _ => {}
    }
    out
}

/// Whether each child is a place below `n`.
fn earlier(children: &[u32], n: usize) -> bool {
    let mut i = 0;
    while i < children.len() {
        if children[i] as usize >= n {
            return false;
        }
        i += 1;
    }
    true
}

/// The height of a node: 0 without children, otherwise one more than the highest child.
fn height(children: &[u32], heights: &[u32]) -> u32 {
    let mut h = 0;
    let mut i = 0;
    while i < children.len() {
        let c = heights[children[i] as usize];
        if c >= h {
            h = c + 1;
        }
        i += 1;
    }
    h
}

fn mark(children: &[u32], used: &mut Vec<bool>) {
    let mut i = 0;
    while i < children.len() {
        used[children[i] as usize] = true;
        i += 1;
    }
}

/// What is known of the nodes read so far: the height of each, whether it is a child, and
/// the bytes of the last.
struct Seen {
    heights: Vec<u32>,
    used: Vec<bool>,
    last: Vec<u8>,
}

/// Whether a node of height `h` and bytes `b` may come next.
fn follows(seen: &Seen, h: u32, b: &[u8]) -> bool {
    let n = seen.heights.len();
    if n == 0 {
        return true;
    }
    let last = seen.heights[n - 1];
    last < h || (last == h && bytes_lt(&seen.last, b))
}

/// Read node `n`: whether it may come next.
fn read(n: &Node, seen: &mut Seen) -> bool {
    let c = children(n);
    if !earlier(&c, seen.heights.len()) {
        return false;
    }
    let h = height(&c, &seen.heights);
    let mut b = Vec::new();
    encode::node(n, &mut b);
    if !follows(seen, h, &b) {
        return false;
    }
    mark(&c, &mut seen.used);
    seen.heights.push(h);
    seen.used.push(false);
    seen.last = b;
    true
}

fn all_used(used: &[bool]) -> bool {
    let mut i = 1;
    while i < used.len() {
        if !used[i - 1] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `e` is the table of its term.
pub fn expr_ok(e: &Expr) -> bool {
    let mut seen = Seen { heights: Vec::new(), used: Vec::new(), last: Vec::new() };
    let mut i = 0;
    while i < e.nodes.len() {
        if !read(&e.nodes[i], &mut seen) {
            return false;
        }
        i += 1;
    }
    e.nodes.len() > 0 && all_used(&seen.used)
}

fn ctors_ok(l: &[Ctor]) -> bool {
    let mut i = 0;
    while i < l.len() {
        if !expr_ok(&l[i].ty) {
            return false;
        }
        i += 1;
    }
    true
}

fn types_ok(l: &[IndType]) -> bool {
    let mut i = 0;
    while i < l.len() {
        if !expr_ok(&l[i].ty) || !ctors_ok(&l[i].ctors) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether each term of `d` is given by its table.
pub fn decl_ok(d: &Decl) -> bool {
    match d {
        Decl::Axiom(c, _) => expr_ok(&c.ty),
        Decl::Stmt(_, c) => expr_ok(&c.ty),
        Decl::Defn(c, v, _, _, _) => expr_ok(&c.ty) && expr_ok(v),
        Decl::Thm(c, v, _) => expr_ok(&c.ty) && expr_ok(v),
        Decl::Opaque(c, v, _, _) => expr_ok(&c.ty) && expr_ok(v),
        Decl::Quot => true,
        Decl::Induct(_, _, types, _) => types_ok(types),
    }
}
