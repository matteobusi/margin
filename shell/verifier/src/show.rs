//! What a reader sees of an accepted receipt (`docs/protocol.md`, "How the verifier shows
//! names"): every term in full, without notation, implicit arguments or coercions to guess.
//!
//! A name is the environment's unless a published leaf defines it: the interface is closed
//! (`cone_closed`), so it can be nothing else. Published names have the mark `†`. A receipt
//! has no names of bound variables: they are `x0`, `x1`, … from the outside in, and a constant
//! with such a name is in `«»`.
//!
//! A short table can stand for a term that is too long to write. So a term is cut at `LIMIT`
//! characters (or `DEPTH` levels), and the text says so.
use crate::Leaf;
use margin_core::ce::{name_eq, Ctor, Decl, Expr, Level, Literal, Name, Node, StmtKind};

const LIMIT: usize = 20_000;
const DEPTH: usize = 500;
/// After a term that is cut.
const CUT: &str = "[CUT: THIS TERM IS NOT SHOWN IN FULL]";

/// Text from the owner: control, invisible and bidirectional characters are escaped.
pub fn text(s: &[u8]) -> String {
    let escape = |c: char| match c {
        '»' => "\\u{bb}".into(),
        '\'' => "'".into(), // common in Lean's names, and harmless
        c => c.escape_debug().to_string(),
    };
    String::from_utf8_lossy(s).chars().map(escape).collect()
}

/// A component that is not a plain identifier, or looks like a bound variable, is in `«»`.
fn component(s: &[u8]) -> String {
    let t = String::from_utf8_lossy(s);
    let bound = t.strip_prefix('x').is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()));
    let plain = !bound && t.chars().all(|c| c.is_alphanumeric() || "_'?!".contains(c));
    if plain && !t.starts_with(|c: char| c.is_numeric()) && !t.is_empty() { text(s) } else { format!("«{}»", text(s)) }
}

pub fn name(n: &Name) -> String {
    let join = |p: &Name, s: String| if let Name::Anonymous = p { s } else { format!("{}.{s}", name(p)) };
    match n {
        Name::Anonymous => "«»".into(),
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
    leaves: &'a [Leaf],
}

/// The text of one term so far.
struct Term<'a> {
    nodes: &'a [Node],
    out: String,
    cut: bool,
}

impl Printer<'_> {
    fn published(&self, n: &Name) -> bool {
        self.leaves.iter().any(|x| x.names.iter().any(|m| name_eq(m, n)))
    }

    fn global(&self, n: &Name) -> String {
        format!("{}{}", name(n), if self.published(n) { "†" } else { "" })
    }

    fn expr(&self, e: &Expr) -> String {
        let mut t = Term { nodes: &e.nodes, out: String::new(), cut: false };
        self.node(&mut t, e.nodes.len().wrapping_sub(1), 0, 0);
        if t.cut { format!("{}\n    {CUT}", t.out) } else { t.out }
    }

    /// Add the term of node `at`, below `bound` bound variables and `depth` other nodes.
    fn node(&self, t: &mut Term, at: usize, bound: u64, depth: usize) {
        if t.cut {
            return;
        }
        if t.out.len() > LIMIT || depth > DEPTH {
            t.cut = true;
            t.out += " …";
            return;
        }
        let nodes = t.nodes;
        let sub = |t: &mut Term, c: &u32, bound| self.node(t, *c as usize, bound, depth + 1);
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
            Some(Node::BVar(i)) => match bound.checked_sub(i.saturating_add(1)) {
                Some(k) => t.out += &format!("x{k}"),
                None => t.out += "<unbound>",
            },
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
                while let Some(Node::App(f, a)) = nodes.get(*head as usize) {
                    head = f;
                    args.push(a);
                }
                t.out += "(";
                sub(t, head, bound);
                for a in args.into_iter().rev() {
                    if t.cut {
                        break;
                    }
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
        let (mut out, mut todo) = (Vec::new(), x.refs.iter().collect::<Vec<_>>());
        while let Some(n) = todo.pop() {
            let shown = name(n);
            if out.contains(&shown) {
                continue;
            }
            if let Some(y) = self.leaves.iter().find(|y| y.names.iter().any(|m| name_eq(m, n))) {
                out.push(shown);
                todo.extend(&y.refs);
            }
        }
        out.sort();
        out
    }
}

/// The published declarations, theorems first.
pub fn leaves(leaves: &[Leaf]) -> String {
    let p = Printer { leaves };
    let mut out = String::new();
    let theorem = |x: &&Leaf| matches!(x.decl, Decl::Stmt(StmtKind::Thm, _));
    let (theorems, others): (Vec<_>, Vec<_>) = leaves.iter().partition(theorem);
    for x in theorems.into_iter().chain(others) {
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

    fn shown(nodes: Vec<Node>) -> String {
        Printer { leaves: &[] }.expr(&Expr { nodes })
    }

    /// `∀ (x0 : N) (x1 : N), f x0 x1`, with `N` and the function once in the table.
    #[test]
    fn bound_variables() {
        let c = |s| Node::Const(str(s), vec![]);
        let t = vec![
            Node::BVar(0), Node::BVar(1), c("N"), c("f"),
            Node::App(3, 1), Node::App(4, 0), Node::Forall(2, 5), Node::Forall(2, 6),
        ];
        assert_eq!(shown(t), "(∀ (x0 : N), (∀ (x1 : N), (f x0 x1)))");
        let t = vec![Node::BVar(0), c("N"), c("n"), Node::Let(1, 2, 0, false)];
        assert_eq!(shown(t), "(let x0 : N := n; x0)");
        assert_eq!(shown(vec![Node::BVar(0)]), "<unbound>");
    }

    /// Terms of 2^60 nodes, and of 100,000 levels: cut, and the text says so.
    #[test]
    fn long_terms_are_cut() {
        let mut t = vec![Node::Const(str("a"), vec![])];
        t.extend((0..60).map(|i| Node::App(i, i)));
        let mut deep = vec![Node::Sort(Level::Zero)];
        deep.extend((0..100_000).map(|i| Node::Forall(0, i)));
        for t in [t, deep] {
            let s = shown(t);
            assert!(s.ends_with(CUT) && s.len() < 2 * LIMIT, "{}", s.len());
        }
    }
}
