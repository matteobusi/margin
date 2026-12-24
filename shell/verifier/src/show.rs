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
//!
//! **Some declarations are set aside**, as they cannot change what the others say. They are listed, and
//! shown on request. What decides is their content, never their names:
//! - a theorem that a published declaration mentions: the kernel accepted its proof, and all proofs
//!   of one statement are equal;
//! - a declaration that decides a statement (`Decidable`, of the environment): all terms of such a type
//!   are equal (`Subsingleton (Decidable p)`), so none can say another thing than the next;
//! - what only these mention.
//!
//! A declaration that no other one mentions is never set aside.
use crate::Leaf;
use margin_core::ce::{name_eq, Ctor, Decl, Expr, Level, Literal, Name, Node, StmtKind};
use serde::Serialize;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

mod notation;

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

/// A component of a name. One that is not a plain identifier, or looks like a bound variable or a part,
/// is in `«»`.
pub fn component(s: &[u8]) -> String {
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
    /// Terms that are written already.
    texts: &'a Texts,
    /// The number of each published name: its place among all of them, from 1.
    numbers: BTreeMap<Vec<u8>, usize>,
    /// How many parts have a name so far.
    parts: Cell<usize>,
    /// The same, in usual notation.
    usual_parts: Cell<usize>,
}

/// Terms of the published declarations, by their address, as text in another form than this file's.
pub type Texts = BTreeMap<*const Expr, String>;

/// The terms that `d` shows, in order.
pub fn terms(d: &Decl) -> Vec<&Expr> {
    match d {
        Decl::Axiom(c, _) | Decl::Thm(c, _) | Decl::Stmt(_, c) => vec![&c.ty],
        Decl::Defn(c, v, ..) | Decl::Opaque(c, v, _) => vec![&c.ty, v],
        Decl::Quot => vec![],
        Decl::Induct(_, _, types, _) => {
            types.iter().flat_map(|t| [&t.ty].into_iter().chain(t.ctors.iter().map(|c| &c.ty))).collect()
        }
    }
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

/// Bound variable `i`, below `bound` bound variables, in a part with these `params`.
fn var(params: &[u64], i: u64, bound: u64) -> String {
    match i.checked_sub(bound) {
        None => format!("x{}", bound - 1 - i),
        Some(i) => params.iter().position(|p| *p == i).map_or("<unbound>".into(), |k| format!("y{k}")),
    }
}

fn listed(l: Vec<String>) -> String {
    if l.is_empty() { String::new() } else { format!("[{}]", l.join(", ")) }
}

/// A name as a key.
pub fn bytes(n: &Name) -> Vec<u8> {
    postcard::to_allocvec(n).expect("a name is data")
}

/// The number of each name that these declarations define.
fn numbered<'a>(leaves: impl Iterator<Item = &'a Leaf>) -> BTreeMap<Vec<u8>, usize> {
    let mut numbers = BTreeMap::new();
    for (i, n) in leaves.flat_map(|x| &x.names).enumerate() {
        numbers.entry(bytes(n)).or_insert(i + 1);
    }
    numbers
}

impl Printer<'_> {

    fn number(&self, n: &Name) -> Option<usize> {
        self.numbers.get(&bytes(n)).copied()
    }

    fn global(&self, n: &Name) -> String {
        name(n) + &self.number(n).map_or(String::new(), |i| format!("†{i}"))
    }

    fn expr(&self, e: &Expr) -> String {
        match self.texts.get(&std::ptr::from_ref(e)) {
            Some(s) => s.replace('\n', "\n    "),
            None => self.term(&e.nodes, FULL),
        }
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
                let args = listed(p.free.iter().map(|i| var(t.params, *i, bound)).collect());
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
            Some(Node::BVar(i)) => t.out += &var(t.params, *i, bound),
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

    /// `d`, with its terms as `expr` writes them.
    fn decl(&self, d: &Decl, expr: impl Fn(&Expr) -> String) -> String {
        let head = |kind: &str, c: &margin_core::ce::ConstVal| {
            let us = c.lparams.iter().map(name).collect::<Vec<_>>().join(", ");
            let us = if us.is_empty() { us } else { format!(".{{{us}}}") };
            format!("{kind} {}{us} :\n    {}", self.global(&c.name), expr(&c.ty))
        };
        match d {
            Decl::Stmt(StmtKind::Thm, c) => head("theorem", c),
            Decl::Defn(c, v, ..) => format!("{} :=\n    {}", head("def", c), expr(v)),
            Decl::Opaque(c, v, ..) => format!("{} :=\n    {}", head("opaque", c), expr(v)),
            Decl::Induct(us, params, types, _) => {
                let us = us.iter().map(name).collect::<Vec<_>>().join(", ");
                let mut out = format!("inductive (universes: {us}; parameters: {params})");
                for t in types {
                    out += &format!("\n  {} :\n    {}", self.global(&t.name), expr(&t.ty));
                    for Ctor { name, ty } in &t.ctors {
                        out += &format!("\n  | {} :\n    {}", self.global(name), expr(ty));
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

    /// The names of a block that its types do not show: the kernel makes them.
    fn recursors(&self, x: &Leaf) -> String {
        let Decl::Induct(_, _, types, _) = &x.decl else { return String::new() };
        let written = types.len() + types.iter().map(|t| t.ctors.len()).sum::<usize>();
        let made: Vec<_> = x.names.iter().skip(written).map(|n| self.global(n)).collect();
        format!("\n  recursors, which the kernel makes from this: {}", made.join(", "))
    }

    fn usual(&self, d: &Decl) -> Option<String> {
        let symbols = notation::Symbols::default();
        let all: Vec<_> = terms(d).into_iter().map(|e| notation::usual(self, e, &symbols, FULL)).collect::<Option<_>>()?;
        let next = Cell::new(0);
        let decl = self.decl(d, |_| {
            next.set(next.get() + 1);
            all[next.get() - 1].clone()
        });
        Some(decl + &symbols.lines())
    }

    fn entry(&self, x: &Leaf) -> Entry {
        let axioms = x.axioms.iter().map(name).collect::<Vec<_>>().join(", ");
        let axioms = if axioms.is_empty() { "none" } else { &axioms };
        let with = |decl: String| format!("{decl}{}\n  axioms: {axioms}", self.recursors(x));
        Entry {
            name: x.names.first().map_or(String::new(), |n| self.global(n)),
            numbers: x.names.iter().filter_map(|n| self.number(n)).collect(),
            text: with(self.decl(&x.decl, |e| self.expr(e))),
            usual: self.usual(&x.decl).map(with),
        }
    }
}

/// A declaration, as it is shown.
#[derive(Clone, Serialize)]
pub struct Entry {
    /// Its first name, with its number.
    pub name: String,
    /// The numbers of all names that it defines.
    pub numbers: Vec<usize>,
    pub text: String,
    /// The same in usual notation (`show/notation.rs`), if its terms are not too large for it.
    pub usual: Option<String>,
}

/// What a reader sees of the published declarations: each is in one of the lists.
#[derive(Serialize)]
pub struct Shown {
    /// What no other declaration mentions: the claims. Theorems first.
    pub claims: Vec<Entry>,
    /// What gives the claims their meaning, as they mention it: the first first.
    pub meaning: Vec<Entry>,
    /// For each claim, the names of `meaning` that it rests on.
    pub rests_on: Vec<Vec<String>>,
    /// Theorems that others mention.
    pub proofs: Vec<Entry>,
    /// Declarations that decide a statement, and that others mention.
    pub decisions: Vec<Entry>,
    /// What only `proofs` and `decisions` mention.
    pub theirs: Vec<Entry>,
}

/// Whether all terms of the type of `x` are equal, as it says that a statement is decidable:
/// `∀ …, Decidable p`, with the environment's `Decidable`, or one of the names that it has for that.
fn decides(x: &Leaf, published: impl Fn(&Name) -> bool) -> bool {
    let ty = match &x.decl {
        Decl::Defn(c, ..) | Decl::Opaque(c, ..) => &c.ty.nodes,
        _ => return false,
    };
    let mut at = ty.len().wrapping_sub(1);
    loop {
        match ty.get(at) {
            Some(Node::Forall(_, b)) => at = *b as usize,
            Some(Node::App(f, _)) => at = *f as usize,
            Some(Node::Const(n, _)) => {
                let top = |s: &str| Name::Str(Box::new(Name::Anonymous), s.into());
                let all = ["Decidable", "DecidableEq", "DecidablePred", "DecidableRel"];
                return !published(n) && all.iter().any(|s| name_eq(n, &top(s)));
            }
            _ => return false,
        }
    }
}

/// The places that `from` reaches, in the order in which they are mentioned; not those that `stop`.
fn reach(from: &[usize], refs: &[Vec<usize>], stop: &[bool]) -> Vec<usize> {
    let mut seen: BTreeSet<usize> = from.iter().copied().collect();
    let mut out = Vec::new();
    let mut todo: std::collections::VecDeque<usize> = from.iter().copied().collect();
    while let Some(i) = todo.pop_front() {
        for j in &refs[i] {
            if !stop[*j] && seen.insert(*j) {
                out.push(*j);
                todo.push_back(*j);
            }
        }
    }
    out
}

/// The declarations of each list, by their places in `leaves`.
struct Order {
    /// `claims`, `meaning`, `proofs`, `decisions` and `theirs` of `Shown`.
    lists: [Vec<usize>; 5],
    /// For each claim, the places of what it rests on.
    rests_on: Vec<Vec<usize>>,
}

fn order(leaves: &[Leaf]) -> Order {
    let mut defines = BTreeMap::new();
    for (i, x) in leaves.iter().enumerate() {
        for n in &x.names {
            defines.entry(bytes(n)).or_insert(i);
        }
    }
    // The other published declarations that each one mentions.
    let place = |n: &Name| defines.get(&bytes(n)).copied();
    let refs = |(i, x): (usize, &Leaf)| x.refs.iter().filter_map(place).filter(|j| *j != i).collect();
    let refs: Vec<Vec<usize>> = leaves.iter().enumerate().map(refs).collect();
    let mentioned: BTreeSet<usize> = refs.iter().flatten().copied().collect();
    let theorem = |i: &usize| matches!(leaves[*i].decl, Decl::Stmt(StmtKind::Thm, _));
    let decision = |i: &usize| decides(&leaves[*i], |n| place(n).is_some());
    let aside: Vec<bool> = (0..leaves.len()).map(|i| mentioned.contains(&i) && (theorem(&i) || decision(&i))).collect();

    let (mut claims, others): (Vec<_>, Vec<_>) = (0..leaves.len()).filter(|i| !mentioned.contains(i)).partition(theorem);
    claims.extend(others);
    let meaning = reach(&claims, &refs, &aside);
    let (proofs, decisions): (Vec<_>, Vec<_>) = (0..leaves.len()).filter(|i| aside[*i]).partition(theorem);
    let given: BTreeSet<usize> = [&claims, &meaning, &proofs, &decisions].into_iter().flatten().copied().collect();
    let theirs: Vec<usize> = (0..leaves.len()).filter(|i| !given.contains(i)).collect();
    let rests_on = claims.iter().map(|c| reach(&[*c], &refs, &aside)).collect();
    Order { lists: [claims, meaning, proofs, decisions, theirs], rests_on }
}

/// The number that `shown` gives to each published name.
pub fn numbers(leaves: &[Leaf]) -> BTreeMap<Vec<u8>, usize> {
    numbered(order(leaves).lists.iter().flatten().map(|i| &leaves[*i]))
}

pub fn shown(leaves: &[Leaf]) -> Shown {
    shown_with(leaves, &Texts::new())
}

/// `shown`, with these texts for the terms that they are of.
pub fn shown_with(leaves: &[Leaf], texts: &Texts) -> Shown {
    let Order { lists, rests_on } = order(leaves);
    let numbers = numbered(lists.iter().flatten().map(|i| &leaves[*i]));
    let p = Printer { texts, numbers, parts: Cell::new(0), usual_parts: Cell::new(0) };
    let names = |i: &usize| leaves[*i].names.first().map_or(String::new(), |n| p.global(n));
    let rests_on = rests_on.iter().map(|l| l.iter().map(names).collect()).collect();
    // In this order: the numbers of the repeated parts go up.
    let [claims, meaning, proofs, decisions, theirs] =
        lists.map(|l| l.iter().map(|i| p.entry(&leaves[*i])).collect::<Vec<_>>());
    Shown { claims, meaning, rests_on, proofs, decisions, theirs }
}

impl Shown {
    /// In words. `full`: with the text of what is set aside; otherwise with its names.
    pub fn words(&self, full: bool) -> String {
        let mut out = String::new();
        for (x, on) in self.claims.iter().zip(&self.rests_on) {
            out += &format!("{}\n", x.text);
            // With one claim, this is all that follows.
            if self.claims.len() > 1 && !on.is_empty() {
                out += &format!("  rests on: {}\n", on.join(", "));
            }
            out.push('\n');
        }
        for x in &self.meaning {
            out += &format!("{}\n\n", x.text);
        }
        let aside = [
            ("theorems, which the kernel checked (all proofs of a statement are equal)", &self.proofs),
            ("ways to decide a statement (all of them are equal)", &self.decisions),
            ("what only these mention", &self.theirs),
        ];
        let count: usize = aside.iter().map(|(_, l)| l.len()).sum();
        if count > 0 {
            out += &format!("Set aside: {count} published declarations that cannot change what the others say.\n");
        }
        for (what, l) in aside.iter().filter(|(_, l)| !l.is_empty()) {
            let names: Vec<_> = l.iter().map(|x| x.name.as_str()).collect();
            out += &format!("\n- {what}: {}\n", names.join(", "));
        }
        if full {
            for x in aside.iter().flat_map(|(_, l)| *l) {
                out += &format!("\n{}\n", x.text);
            }
        }
        out
    }
}

/// All published declarations, in words.
pub fn leaves(leaves: &[Leaf]) -> String {
    shown(leaves).words(true)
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
            // `a` is a claim too, as nothing mentions it.
            assert!(s.contains(&format!("def claim†2 :\n    Prop :=\n    {}†3", name(&b))), "{s}");
            assert!(s.contains(&format!("def {}†1 :\n    Prop :=\n    True\n", name(&a))), "{s}");
            assert!(s.contains(&format!("  rests on: {}†3\n", name(&b))), "{s}");
        }
    }

    /// A definition, or a theorem without `v`, of type `ty`.
    fn leaf(n: &str, ty: Vec<Node>, v: Option<Node>, refs: &[&str]) -> Leaf {
        use margin_core::ce::{ConstVal, Hints, Safety};
        let c = ConstVal { name: str(n), lparams: vec![], ty: Expr { nodes: ty } };
        let decl = match v {
            Some(v) => Decl::Defn(c, Expr { nodes: vec![v] }, Hints::Abbrev, Safety::Safe),
            None => Decl::Stmt(StmtKind::Thm, c),
        };
        Leaf { decl, axioms: vec![], names: vec![str(n)], refs: refs.iter().map(|r| str(r)).collect() }
    }

    fn names(l: &[Entry]) -> Vec<&str> {
        l.iter().map(|x| x.name.split('†').next().unwrap()).collect()
    }

    /// `∀ _ : N, head N`.
    fn of(head: &str) -> Vec<Node> {
        vec![c("N"), c(head), Node::App(1, 0), Node::Forall(0, 2)]
    }

    #[test]
    fn what_is_set_aside() {
        let l = [
            leaf("lemma", vec![c("Good")], None, &["Good", "OnlyLemma"]),
            leaf("OnlyLemma", vec![Node::Sort(Level::Zero)], Some(c("True")), &[]),
            leaf("inst", of("DecidableEq"), Some(c("help")), &["help"]),
            leaf("help", vec![c("N")], Some(c("n")), &[]),
            leaf("Good", vec![c("N")], Some(c("shared")), &["shared", "lemma", "inst", "Good"]),
            leaf("shared", vec![c("N")], Some(c("n")), &[]),
            leaf("claim", vec![c("Good")], None, &["Good"]),
            leaf("alone", of("Decidable"), Some(c("shared")), &["shared"]),
        ];
        let s = shown(&l);
        // `alone` decides something, but nothing mentions it: it is a claim.
        assert_eq!(names(&s.claims), ["claim", "alone"]);
        assert_eq!(names(&s.meaning), ["Good", "shared"]);
        assert_eq!(s.rests_on, [vec!["Good†3", "shared†4"], vec!["shared†4"]]);
        assert_eq!(names(&s.proofs), ["lemma"]);
        assert_eq!(names(&s.decisions), ["inst"]);
        assert_eq!(names(&s.theirs), ["OnlyLemma", "help"]);
        // The short form names all; the full one shows all.
        for x in [&s.proofs, &s.decisions, &s.theirs].into_iter().flatten() {
            assert!(s.words(false).contains(&x.name) && !s.words(false).contains(&x.text));
            assert!(s.words(true).contains(&x.text));
        }
    }

    /// A name does not put a declaration aside: only its content does.
    #[test]
    fn names_do_not_decide() {
        for n in ["_proof_1", "decEq", "noConfusion", "instDecidableEq", "match_1"] {
            let l = [leaf("claim", vec![c(n)], None, &[n]), leaf(n, vec![c("N")], Some(c("n")), &[])];
            assert_eq!(names(&shown(&l).meaning), [n]);
        }
        // Not Lean's `Decidable`, but one of the owner's; and something that only holds a decision.
        let l = [
            leaf("claim", vec![c("bad")], None, &["bad", "worse"]),
            leaf("bad", of("Decidable"), Some(c("n")), &["Decidable"]),
            leaf("Decidable", vec![c("N")], Some(c("n")), &[]),
            leaf("worse", vec![c("Decidable"), c("List"), Node::App(1, 0)], Some(c("n")), &[]),
        ];
        let s = shown(&l);
        assert_eq!((names(&s.meaning), s.decisions.len()), (vec!["bad", "worse", "Decidable"], 0));
    }

    fn shown_term(nodes: Vec<Node>, full: u64) -> String {
        Printer { texts: &Texts::new(), numbers: BTreeMap::new(), parts: Cell::new(0), usual_parts: Cell::new(0) }.term(&nodes, full)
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
        assert_eq!(shown_term(t, FULL), "(∀ (x0 : N), (∀ (x1 : N), (f x0 x1)))");
        let t = vec![Node::BVar(0), c("N"), c("n"), Node::Let(1, 2, 0, false)];
        assert_eq!(shown_term(t, FULL), "(let x0 : N := n; x0)");
        assert_eq!(shown_term(vec![Node::BVar(0)], FULL), "<unbound>");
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
            shown_term(t.clone(), 0),
            "(∀ (x0 : N), (∀ (x1 : N), (g s1[x0, x1] (fun (x2 : N), s1[x1, x2]))))\n      s1[y0, y1] := (f y1 y0 y0)"
        );
        assert_eq!(shown_term(t, FULL), "(∀ (x0 : N), (∀ (x1 : N), (g (f x1 x0 x0) (fun (x2 : N), (f x2 x1 x1)))))");
    }

    /// Terms of 2^60 nodes, and of 100,000 levels, are shown whole. (Each node adds a few
    /// characters, and the variables that it mentions if it has a name.)
    #[test]
    fn nothing_is_left_out() {
        let mut t = vec![c("a")];
        t.extend((0..60).map(|i| Node::App(i, i)));
        let s = shown_term(t, FULL);
        assert!(s.starts_with("(s58 s58)\n") && s.ends_with("\n      s58 := (s57 s57)"), "{s}");
        let mut deep = vec![Node::Sort(Level::Zero)];
        deep.extend((0..100_000).map(|i| Node::Forall(0, i)));
        assert_eq!(shown_term(deep, FULL).matches('∀').count(), 100_000);
    }
}
