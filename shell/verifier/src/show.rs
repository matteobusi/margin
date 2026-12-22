//! What a reader sees of an accepted receipt (`docs/protocol.md`, "How the verifier shows
//! names"): every term in full, without notation, implicit arguments or coercions to guess.
//!
//! A name is the environment's unless a published leaf defines it: the interface is closed
//! (`cone_closed`), so it can be nothing else. Published names have the mark `†`. A bound
//! variable has a number, `x#3`, so two with one name are not confused.
use crate::Leaf;
use margin_core::ce::{name_eq, Ctor, Decl, Expr, Level, Literal, Name, StmtKind};

/// Text from the owner: control, invisible and bidirectional characters are escaped.
pub fn text(s: &[u8]) -> String {
    String::from_utf8_lossy(s).chars().map(|c| if c == '»' { "\\u{bb}".into() } else { c.escape_debug().to_string() }).collect()
}

/// A component that is not a plain identifier is in `«»`.
fn component(s: &[u8]) -> String {
    let t = String::from_utf8_lossy(s);
    let plain = t.chars().all(|c| c.is_alphanumeric() || "_'?!".contains(c));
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
    /// The names of the bound variables in scope.
    bound: Vec<String>,
}

impl Printer<'_> {
    fn published(&self, n: &Name) -> bool {
        self.leaves.iter().any(|x| x.names.iter().any(|m| name_eq(m, n)))
    }

    fn global(&self, n: &Name) -> String {
        format!("{}{}", name(n), if self.published(n) { "†" } else { "" })
    }

    fn binder(&mut self, open: &str, n: &Name, ty: &Expr, body: &Expr) -> String {
        let ty = self.expr(ty);
        let x = format!("{}#{}", name(n), self.bound.len());
        self.bound.push(x.clone());
        let body = self.expr(body);
        self.bound.pop();
        format!("({open} ({x} : {ty}), {body})")
    }

    fn expr(&mut self, e: &Expr) -> String {
        match e {
            Expr::BVar(i) => {
                let k = usize::try_from(*i).ok().and_then(|i| self.bound.len().checked_sub(i + 1));
                k.map_or("<unbound>".into(), |k| self.bound[k].clone())
            }
            Expr::Sort(Level::Zero) => "Prop".into(),
            Expr::Sort(l) => format!("Sort {}", level(l)),
            Expr::Const(n, us) if us.is_empty() => self.global(n),
            Expr::Const(n, us) => {
                format!("{}.{{{}}}", self.global(n), us.iter().map(level).collect::<Vec<_>>().join(", "))
            }
            Expr::App(f, a) => {
                let f = self.expr(f);
                // `(f a) b` is shown `(f a b)`.
                let f = if f.starts_with('(') && matches!(e, Expr::App(g, _) if matches!(**g, Expr::App(..))) {
                    f[1..f.len() - 1].to_string()
                } else {
                    f
                };
                format!("({f} {})", self.expr(a))
            }
            Expr::Lam(n, t, b, _) => self.binder("fun", n, t, b),
            Expr::Forall(n, t, b, _) => self.binder("∀", n, t, b),
            Expr::Let(n, t, v, b, _) => {
                let v = self.expr(v);
                format!("(let := {v}; {})", self.binder("in", n, t, b))
            }
            Expr::Lit(Literal::Nat(d)) => number(d),
            Expr::Lit(Literal::Str(s)) => format!("\"{}\"", text(s)),
            Expr::Proj(s, i, x) => format!("({}.proj[{i}] {})", self.global(s), self.expr(x)),
        }
    }

    fn decl(&mut self, d: &Decl) -> String {
        let head = |kind: &str, c: &margin_core::ce::ConstVal, p: &mut Self| {
            let us = c.lparams.iter().map(name).collect::<Vec<_>>().join(", ");
            let us = if us.is_empty() { us } else { format!(".{{{us}}}") };
            format!("{kind} {}{us} :\n    {}", p.global(&c.name), p.expr(&c.ty))
        };
        match d {
            Decl::Stmt(StmtKind::Thm, c) => head("theorem", c, self),
            Decl::Defn(c, v, ..) => format!("{} :=\n    {}", head("def", c, self), self.expr(v)),
            Decl::Opaque(c, v, ..) => format!("{} :=\n    {}", head("opaque", c, self), self.expr(v)),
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
            Decl::Axiom(c, _) => head("AXIOM", c, self),
            Decl::Thm(c, ..) => head("theorem (with its proof)", c, self),
            Decl::Stmt(_, c) => head("STATEMENT ONLY", c, self),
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
    let mut p = Printer { leaves, bound: vec![] };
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

#[test]
fn owners_text_is_escaped() {
    let n = Name::Str(Box::new(Name::Anonymous), "a\u{202e}b».c".as_bytes().to_vec());
    assert_eq!(name(&n), "«a\\u{202e}b\\u{bb}.c»");
    assert_eq!(name(&Name::Str(Box::new(Name::Anonymous), b"1".to_vec())), "«1»");
    assert_eq!(name(&Name::Num(Box::new(Name::Anonymous), 1)), "1");
}
