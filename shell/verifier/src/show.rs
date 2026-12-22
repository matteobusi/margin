//! What a reader sees of an accepted receipt (`docs/protocol.md`, "How the verifier shows
//! names"): every term in full, without notation, implicit arguments or coercions to guess.
//!
//! A name is the environment's unless a published leaf defines it: the interface is closed
//! (`cone_closed`), so it can be nothing else. **A published name has the mark `†` and a number of
//! its own**: `Good†2`. Two names can look the same, or use letters that do; the numbers are
//! those of two declarations. A receipt
//! has no names of bound variables: they are `x0`, `x1`, … from the outside in, and a constant
//! with such a name is in `«»`.
//!
//! **Nothing is left out.** A term can be too long to write, because it repeats its parts. Then
//! each repeated part is written once, below the term, under a name: `s4[y0, y1] := …`. The `y`s
//! stand for the bound variables that the part mentions; where the part is used, `s4[x2, x5]` says
//! which they are. A part mentions only parts with lower numbers.
use crate::Leaf;
use margin_core::ce::{name_eq, Ctor, Decl, Expr, Level, Literal, Name, Node, StmtKind};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

/// A term of at most `FULL` nodes, written as a tree, is written in full.
const FULL: u64 = 1000;
/// A repeated part with fewer nodes is written each time.
const SMALL: u64 = 6;
/// So that a deep term does not exhaust the stack, a part of this height has a name too.
const HEIGHT: u32 = 200;

/// Text from the owner: control, invisible and bidirectional characters are escaped.
pub fn text(s: &[u8]) -> String {
    let escape = |c: char| match c {
        '»' => "\\u{bb}".into(),
        '\'' => "'".into(), // common in Lean's names, and harmless
        c => c.escape_debug().to_string(),
    };
    String::from_utf8_lossy(s).chars().map(escape).collect()
}

/// A component that is not a plain identifier, or looks like a bound variable or a part, is in
/// `«»`.
fn component(s: &[u8]) -> String {
    let t = String::from_utf8_lossy(s);
    let bound = t.strip_prefix(['x', 'y', 's']).is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()));
    let plain = !bound && t.chars().all(|c| c.is_alphanumeric() || "_'?!".contains(c));
    if plain && !t.starts_with(|c: char| c.is_numeric()) && !t.is_empty() { text(s) } else { format!("«{}»", text(s)) }
}

pub fn name(n: &Name) -> String {
    let join = |p: &Name, s: String| if let Name::Anonymous = p { s } else { format!("{}.{s}", name(p)) };
    match n {
        Name::Anonymous => "[anonymous]".into(),
        Name::Str(p, s) => join(p, component(s)),
        Name::Num(p, i) => join(p, i.to_string()),
    }
}

fn level(l: &Level) -> String {
    match l {
        Level::Zero => "0".into(),
        Level::Succ(a) => format!("({}+1)", level(a)),
        Level::Max(a, b) => format!("(max {} {})", level(a), level(b)),
        Level::IMax(a, b) => format!("(imax {} {})", level(a), level(b)),
        Level::Param(n) => name(n),
    }
}

/// A number from its base-256 digits, low first: in hexadecimal if it is large.
fn number(digits: &[u8]) -> String {
    if digits.len() <= 16 {
        digits.iter().rev().fold(0u128, |n, d| n * 256 + u128::from(*d)).to_string()
    } else {
        digits.iter().rev().fold("0x".into(), |s, d| format!("{s}{d:02x}"))
    }
}

struct Printer<'a> {
    /// The published declarations, in the order in which they are shown.
    leaves: Vec<&'a Leaf>,
    /// How many parts have a name so far.
    parts: Cell<usize>,
}

fn children(n: &Node) -> Vec<usize> {
    let l = match n {
        Node::App(a, b) | Node::Lam(a, b) | Node::Forall(a, b) => vec![*a, *b],
        Node::Let(a, b, c, _) => vec![*a, *b, *c],
        Node::Proj(_, _, a) => vec![*a],
        _ => vec![],
    };
    l.into_iter().map(|c| c as usize).collect()
}

/// A part of a term with a name of its own.
struct Part {
    number: usize,
    /// The bound variables of the term that it mentions (de Bruijn indices), the outermost first.
    free: Vec<u64>,
}

/// Which nodes of a term have a name: none, if the term as a tree has at most `full` nodes.
fn parts(nodes: &[Node], full: u64, next: &Cell<usize>) -> Vec<Option<Part>> {
    let mut uses = vec![0u32; nodes.len()];
    for c in nodes.iter().flat_map(children) {
        uses[c] += 1;
    }
    // Of each node as a tree: its nodes, and its height.
    let (mut size, mut height) = (Vec::<u64>::new(), Vec::<u32>::new());
    for n in nodes {
        size.push(children(n).iter().fold(1, |s, c| s.saturating_add(size[*c])));
        height.push(children(n).iter().map(|c| height[*c] + 1).max().unwrap_or(0));
    }
    let all = size.last().is_none_or(|s| *s <= full) && height.last().is_none_or(|h| *h < HEIGHT);
    if all {
        return nodes.iter().map(|_| None).collect();
    }
    // The variables that a node mentions, until its last use; its height above named parts.
    let mut free: Vec<BTreeSet<u64>> = Vec::new();
    let mut left = uses.clone();
    let mut above = vec![0u32; nodes.len()];
    let mut out = Vec::new();
    for (i, n) in nodes.iter().enumerate() {
        // The last child of a binder is below one more variable.
        let binds = matches!(n, Node::Lam(..) | Node::Forall(..) | Node::Let(..));
        let mut vars = BTreeSet::new();
        if let Node::BVar(i) = n {
            vars.insert(*i);
        }
        for (k, c) in children(n).iter().enumerate() {
            let under = u64::from(binds && k + 1 == children(n).len());
            left[*c] -= 1;
            if left[*c] == 0 && under == 0 {
                vars.append(&mut free[*c]);
            } else {
                vars.extend(free[*c].iter().filter_map(|i| i.checked_sub(under)));
            }
            if left[*c] == 0 {
                free[*c].clear();
            }
        }
        above[i] = children(n).iter().map(|c| above[*c] + 1).max().unwrap_or(0);
        let repeated = uses[i] > 1 && size[i] >= SMALL;
        out.push((i + 1 < nodes.len() && (repeated || above[i] >= HEIGHT)).then(|| {
            above[i] = 0;
            next.set(next.get() + 1);
            Part { number: next.get(), free: vars.iter().rev().copied().collect() }
        }));
        free.push(vars);
    }
    out
}

/// A term that is being written.
struct Term<'a> {
    nodes: &'a [Node],
    parts: &'a [Option<Part>],
    /// The variables that `y0`, `y1`, … stand for, in the part that is being written.
    params: &'a [u64],
    out: String,
}

impl Term<'_> {
    /// Bound variable `i`, below `bound` bound variables.
    fn var(&self, i: u64, bound: u64) -> String {
        match i.checked_sub(bound) {
            None => format!("x{}", bound - 1 - i),
            Some(i) => self.params.iter().position(|p| *p == i).map_or("<unbound>".into(), |k| format!("y{k}")),
        }
    }
}

fn listed(l: Vec<String>) -> String {
    if l.is_empty() { String::new() } else { format!("[{}]", l.join(", ")) }
}

impl Printer<'_> {
    /// The number of a published name: its place among all of them, from 1.
    fn number(&self, n: &Name) -> Option<usize> {
        self.leaves.iter().flat_map(|x| &x.names).position(|m| name_eq(m, n)).map(|i| i + 1)
    }

    fn global(&self, n: &Name) -> String {
        name(n) + &self.number(n).map_or(String::new(), |i| format!("†{i}"))
    }

    fn expr(&self, e: &Expr) -> String {
        self.term(&e.nodes, FULL)
    }

    /// The term, and below it its parts, if some have a name.
    fn term(&self, nodes: &[Node], full: u64) -> String {
        let parts = parts(nodes, full, &self.parts);
        let write = |at: usize, params: &[u64]| {
            let mut t = Term { nodes, parts: &parts, params, out: String::new() };
            self.node(&mut t, at, 0);
            t.out
        };
        let mut out = write(nodes.len().wrapping_sub(1), &[]);
        for (at, p) in parts.iter().enumerate() {
            if let Some(p) = p {
                let params = listed((0..p.free.len()).map(|k| format!("y{k}")).collect());
                out += &format!("\n      s{}{params} := {}", p.number, write(at, &p.free));
            }
        }
        out
    }

    /// Add child `c`: its name, if it has one.
    fn child(&self, t: &mut Term, c: u32, bound: u64) {
        match t.parts.get(c as usize) {
            Some(Some(p)) => {
                let args = listed(p.free.iter().map(|i| t.var(*i, bound)).collect());
                t.out += &format!("s{}{args}", p.number);
            }
            _ => self.node(t, c as usize, bound),
        }
    }

    /// Add node `at`, below `bound` bound variables.
    fn node(&self, t: &mut Term, at: usize, bound: u64) {
        let nodes = t.nodes;
        let sub = |t: &mut Term, c: &u32, bound| self.child(t, *c, bound);
        // `(open x : type sep body)`, and for a `let` the value after the type.
        let binder = |t: &mut Term, open: &str, ty: &u32, v: Option<&u32>, sep: &str, body: &u32| {
            t.out += &format!("({open}x{bound} : ");
            sub(t, ty, bound);
            if let Some(v) = v {
                t.out += " := ";
                sub(t, v, bound);
            }
            t.out += sep;
            sub(t, body, bound + 1);
            t.out += ")";
        };
        match nodes.get(at) {
            None => t.out += "<no term>",
            Some(Node::BVar(i)) => t.out += &t.var(*i, bound),
            Some(Node::Sort(Level::Zero)) => t.out += "Prop",
            Some(Node::Sort(l)) => t.out += &format!("Sort {}", level(l)),
            Some(Node::Const(n, us)) => {
                t.out += &self.global(n);
                if !us.is_empty() {
                    t.out += &format!(".{{{}}}", us.iter().map(level).collect::<Vec<_>>().join(", "));
                }
            }
            // `((f a) b)` is shown `(f a b)`.
            Some(Node::App(f, a)) => {
                let (mut head, mut args) = (f, vec![a]);
                while let (Some(Node::App(f, a)), Some(None)) = (nodes.get(*head as usize), t.parts.get(*head as usize)) {
                    head = f;
                    args.push(a);
                }
                t.out += "(";
                sub(t, head, bound);
                for a in args.into_iter().rev() {
                    t.out += " ";
                    sub(t, a, bound);
                }
                t.out += ")";
            }
            Some(Node::Lam(ty, b)) => binder(t, "fun (", ty, None, "), ", b),
            Some(Node::Forall(ty, b)) => binder(t, "∀ (", ty, None, "), ", b),
            Some(Node::Let(ty, v, b, _)) => binder(t, "let ", ty, Some(v), "; ", b),
            Some(Node::Lit(Literal::Nat(d))) => t.out += &number(d),
            Some(Node::Lit(Literal::Str(s))) => t.out += &format!("\"{}\"", text(s)),
            Some(Node::Proj(s, i, x)) => {
                t.out += &format!("({}.proj[{i}] ", self.global(s));
                sub(t, x, bound);
                t.out += ")";
            }
        }
    }

    fn decl(&self, d: &Decl) -> String {
        let head = |kind: &str, c: &margin_core::ce::ConstVal| {
            let us = c.lparams.iter().map(name).collect::<Vec<_>>().join(", ");
            let us = if us.is_empty() { us } else { format!(".{{{us}}}") };
            format!("{kind} {}{us} :\n    {}", self.global(&c.name), self.expr(&c.ty))
        };
        match d {
            Decl::Stmt(StmtKind::Thm, c) => head("theorem", c),
            Decl::Defn(c, v, ..) => format!("{} :=\n    {}", head("def", c), self.expr(v)),
            Decl::Opaque(c, v, ..) => format!("{} :=\n    {}", head("opaque", c), self.expr(v)),
            Decl::Induct(us, params, types, _) => {
                let us = us.iter().map(name).collect::<Vec<_>>().join(", ");
                let mut out = format!("inductive (universes: {us}; parameters: {params})");
                for t in types {
                    out += &format!("\n  {} :\n    {}", self.global(&t.name), self.expr(&t.ty));
                    for Ctor { name, ty } in &t.ctors {
                        out += &format!("\n  | {} :\n    {}", self.global(name), self.expr(ty));
                    }
                }
                out
            }
            // The guest publishes none of these (`user_kinds`, `is_entry`).
            Decl::Axiom(c, _) => head("AXIOM", c),
            Decl::Thm(c, ..) => head("theorem (with its proof)", c),
            Decl::Stmt(_, c) => head("STATEMENT ONLY", c),
            Decl::Quot => "Quot".into(),
        }
    }

    /// The published names that `x` reaches, through published definitions.
    fn reached(&self, x: &Leaf) -> Vec<String> {
        let (mut out, mut todo) = (BTreeMap::new(), x.refs.iter().collect::<Vec<_>>());
        while let Some(n) = todo.pop() {
            let Some(i) = self.number(n) else { continue };
            if out.insert(i, self.global(n)).is_none() {
                let y = self.leaves.iter().find(|y| y.names.iter().any(|m| name_eq(m, n)));
                todo.extend(y.iter().flat_map(|y| &y.refs));
            }
        }
        out.into_values().collect()
    }
}

/// The published declarations, theorems first.
pub fn leaves(leaves: &[Leaf]) -> String {
    let theorem = |x: &&Leaf| matches!(x.decl, Decl::Stmt(StmtKind::Thm, _));
    let (mut shown, others): (Vec<_>, Vec<_>) = leaves.iter().partition(theorem);
    shown.extend(others);
    let p = Printer { leaves: shown, parts: Cell::new(0) };
    let mut out = String::new();
    for x in &p.leaves {
        let axioms = x.axioms.iter().map(name).collect::<Vec<_>>().join(", ");
        out += &format!("{}\n  axioms: {}\n", p.decl(&x.decl), if axioms.is_empty() { "none" } else { &axioms });
        let reached = p.reached(x).join(", ");
        if !reached.is_empty() {
            out += &format!("  rests on these published names: {reached}\n");
        }
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn str(s: &str) -> Name {
        Name::Str(Box::new(Name::Anonymous), s.as_bytes().to_vec())
    }

    #[test]
    fn owners_text_is_escaped() {
        assert_eq!(name(&str("a\u{202e}b».c")), "«a\\u{202e}b\\u{bb}.c»");
        assert_eq!(name(&str("1")), "«1»");
        assert_eq!(name(&str("x1")), "«x1»");
        assert_eq!(name(&str("xs")), "xs");
        assert_eq!(name(&str("add_comm'")), "add_comm'");
        assert_eq!(text(b"a\"\\"), "a\\\"\\\\");
        assert_eq!(name(&Name::Num(Box::new(Name::Anonymous), 1)), "1");
    }

    /// `Good` twice, once with a Cyrillic letter; and the two names without letters.
    #[test]
    fn names_that_look_the_same() {
        let def = |n: &Name, v: Node, refs| Leaf {
            decl: Decl::Defn(
                margin_core::ce::ConstVal { name: n.clone(), lparams: vec![], ty: Expr { nodes: vec![Node::Sort(Level::Zero)] } },
                Expr { nodes: vec![v] },
                margin_core::ce::Hints::Abbrev,
                margin_core::ce::Safety::Safe,
            ),
            axioms: vec![],
            names: vec![n.clone()],
            refs,
        };
        for (a, b) in [(str("Good"), str("G\u{43e}od")), (Name::Anonymous, str(""))] {
            let claim = def(&str("claim"), Node::Const(b.clone(), vec![]), vec![b.clone()]);
            let l = [def(&a, c("True"), vec![]), def(&b, c("False"), vec![]), claim];
            let s = leaves(&l);
            assert!(s.contains(&format!("def claim†3 :\n    Prop :=\n    {}†2", name(&b))), "{s}");
            assert!(s.contains(&format!("def {}†1 :\n    Prop :=\n    True\n", name(&a))), "{s}");
            assert!(s.contains(&format!("published names: {}†2\n", name(&b))), "{s}");
        }
    }

    fn shown(nodes: Vec<Node>, full: u64) -> String {
        Printer { leaves: vec![], parts: Cell::new(0) }.term(&nodes, full)
    }

    fn c(s: &str) -> Node {
        Node::Const(str(s), vec![])
    }

    /// `∀ (x0 : N) (x1 : N), f x0 x1`, with `N` and the function once in the table.
    #[test]
    fn bound_variables() {
        let t = vec![
            Node::BVar(0), Node::BVar(1), c("N"), c("f"),
            Node::App(3, 1), Node::App(4, 0), Node::Forall(2, 5), Node::Forall(2, 6),
        ];
        assert_eq!(shown(t, FULL), "(∀ (x0 : N), (∀ (x1 : N), (f x0 x1)))");
        let t = vec![Node::BVar(0), c("N"), c("n"), Node::Let(1, 2, 0, false)];
        assert_eq!(shown(t, FULL), "(let x0 : N := n; x0)");
        assert_eq!(shown(vec![Node::BVar(0)], FULL), "<unbound>");
    }

    /// One node, `f #0 #1 #1`, below two variables and below three: it is not the same term in
    /// the two places, and the arguments say so.
    #[test]
    fn repeated_parts_have_names() {
        let t = vec![
            Node::BVar(0), Node::BVar(1), c("N"), c("f"), c("g"),
            Node::App(3, 0), Node::App(5, 1), Node::App(6, 1), // 7: f #0 #1 #1
            Node::Lam(2, 7), Node::App(4, 7), Node::App(9, 8), // 10: g 7 (fun _ : N, 7)
            Node::Forall(2, 10), Node::Forall(2, 11),
        ];
        assert_eq!(
            shown(t.clone(), 0),
            "(∀ (x0 : N), (∀ (x1 : N), (g s1[x0, x1] (fun (x2 : N), s1[x1, x2]))))\n      s1[y0, y1] := (f y1 y0 y0)"
        );
        assert_eq!(shown(t, FULL), "(∀ (x0 : N), (∀ (x1 : N), (g (f x1 x0 x0) (fun (x2 : N), (f x2 x1 x1)))))");
    }

    /// Terms of 2^60 nodes, and of 100,000 levels, are shown whole. (Each node adds a few
    /// characters, and the variables that it mentions if it has a name.)
    #[test]
    fn nothing_is_left_out() {
        let mut t = vec![c("a")];
        t.extend((0..60).map(|i| Node::App(i, i)));
        let s = shown(t, FULL);
        assert!(s.starts_with("(s58 s58)\n") && s.ends_with("\n      s58 := (s57 s57)"), "{s}");
        let mut deep = vec![Node::Sort(Level::Zero)];
        deep.extend((0..100_000).map(|i| Node::Forall(0, i)));
        assert_eq!(shown(deep, FULL).matches('∀').count(), 100_000);
    }
}
