//! Terms in the notation that is usual in Lean, for the website. There is no Lean there to read a text back, as in
//! `margin show`. So **this form says what it leaves out**, and a test reads it back
//! (`tests::reads_back`). It leaves out only
//! - types, and universe levels, that what is written determines: `a = b`, not `Eq T a b`;
//! - the way in which an `if` decides its condition: all ways are equal.
//!
//! What a symbol means depends on more: `+` is what an instance says, and the owner can make odd ones. So
//! below each declaration there is a line for each symbol: `+ is HAdd.hAdd with instHAdd Nat instAddNat`. If
//! a declaration uses `+` with another instance too, that one is `+₂`, with its own line.
//!
//! Only names of the environment have a notation, never the owner's.
use super::{listed, number, parts, text, Expr, Level, Literal, Name, Node, Part, Printer};
use std::cell::RefCell;

/// How tightly a text binds, as in Lean: an application, and what needs no parentheses.
const APP: u8 = 99;
const MAX: u8 = 100;

enum Form {
    /// The precedences of the left side, of the right side, and of the whole.
    Infix(u8, u8, u8),
    /// The same, with the last argument on the left.
    Swapped(u8, u8, u8),
    /// The precedence of the argument, and of the whole.
    Prefix(u8, u8),
    Postfix,
    /// `∃ x0 : T, p`: the first argument is `T`, the last a function.
    Binder,
    /// `{x0 : T | p}`: the same, with this between.
    Set(&'static str),
    /// `∑ x0 ∈ s, f`.
    Big,
    /// `(↑a : T)`: the first argument is `T`.
    Cast,
    /// `(∅ : T)`: the first argument is `T`.
    Typed,
}
use Form::*;

/// A constant of the environment: its name, how many arguments come before those that its notation shows,
/// which of them is its instance, the symbol, and the form.
type Row = (&'static str, usize, Option<usize>, &'static str, Form);

#[rustfmt::skip]
const TABLE: &[Row] = &[
    ("Iff", 0, None, "↔", Infix(21, 21, 20)),
    ("Or", 0, None, "∨", Infix(31, 30, 30)),
    ("And", 0, None, "∧", Infix(36, 35, 35)),
    ("Not", 0, None, "¬", Prefix(40, 40)),
    ("Eq", 1, None, "=", Infix(51, 51, 50)),
    ("Ne", 1, None, "≠", Infix(51, 51, 50)),
    ("LE.le", 2, Some(1), "≤", Infix(51, 51, 50)),
    ("LT.lt", 2, Some(1), "<", Infix(51, 51, 50)),
    ("GE.ge", 2, Some(1), "≥", Infix(51, 51, 50)),
    ("GT.gt", 2, Some(1), ">", Infix(51, 51, 50)),
    ("Dvd.dvd", 2, Some(1), "∣", Infix(51, 51, 50)),
    ("HasSubset.Subset", 2, Some(1), "⊆", Infix(51, 51, 50)),
    ("HasSSubset.SSubset", 2, Some(1), "⊂", Infix(51, 51, 50)),
    ("Membership.mem", 3, Some(2), "∈", Swapped(51, 51, 50)),
    ("BEq.beq", 2, Some(1), "==", Infix(51, 51, 50)),
    ("or", 0, None, "||", Infix(31, 31, 30)),
    ("and", 0, None, "&&", Infix(36, 36, 35)),
    ("HAdd.hAdd", 4, Some(3), "+", Infix(65, 66, 65)),
    ("HSub.hSub", 4, Some(3), "-", Infix(65, 66, 65)),
    ("HMul.hMul", 4, Some(3), "*", Infix(70, 71, 70)),
    ("HDiv.hDiv", 4, Some(3), "/", Infix(70, 71, 70)),
    ("HMod.hMod", 4, Some(3), "%", Infix(70, 71, 70)),
    ("HPow.hPow", 4, Some(3), "^", Infix(76, 75, 75)),
    ("HSMul.hSMul", 4, Some(3), "•", Infix(74, 73, 73)),
    ("HAppend.hAppend", 4, Some(3), "++", Infix(65, 66, 65)),
    ("Union.union", 2, Some(1), "∪", Infix(65, 66, 65)),
    ("Inter.inter", 2, Some(1), "∩", Infix(70, 71, 70)),
    ("SDiff.sdiff", 2, Some(1), "\\", Infix(71, 71, 70)),
    ("List.cons", 1, None, "::", Infix(68, 67, 67)),
    ("Function.comp", 3, None, "∘", Infix(91, 90, 90)),
    ("Prod", 0, None, "×", Infix(36, 35, 35)),
    ("Neg.neg", 2, Some(1), "-", Prefix(75, 75)),
    ("Inv.inv", 2, Some(1), "⁻¹", Postfix),
    ("Exists", 1, None, "∃", Binder),
    ("ExistsUnique", 1, None, "∃!", Binder),
    ("setOf", 1, None, "|", Set(" | ")),
    ("Subtype", 1, None, "//", Set(" // ")),
    ("Finset.sum", 3, Some(2), "∑", Big),
    ("Finset.prod", 3, Some(2), "∏", Big),
    ("Nat.cast", 2, Some(1), "↑", Cast),
    ("Int.cast", 2, Some(1), "↑", Cast),
    ("Rat.cast", 2, Some(1), "↑", Cast),
    ("EmptyCollection.emptyCollection", 2, Some(1), "∅", Typed),
    ("List.nil", 1, None, "[]", Typed),
];

const TYPES: &[(&str, &str)] = &[("Nat", "ℕ"), ("Int", "ℤ"), ("Rat", "ℚ"), ("Real", "ℝ"), ("Complex", "ℂ")];

/// The symbols that a declaration uses, each with what it stands for: `HAdd.hAdd with …`.
#[derive(Default)]
pub(super) struct Symbols(RefCell<Vec<(String, Vec<String>)>>);

impl Symbols {
    /// `symbol`, with a number if it stood for another thing before.
    fn write(&self, symbol: &str, name: &str, instance: &str) -> String {
        let is = format!("{name} with {instance}");
        let mut all = self.0.borrow_mut();
        // `a - b` and `-a` are told apart by their place.
        let same = |x: &(String, Vec<String>)| x.0 == symbol && (symbol != "-" || x.1[0].starts_with(&format!("{name} ")));
        let i = all.iter().position(same).unwrap_or_else(|| {
            all.push((symbol.into(), vec![]));
            all.len() - 1
        });
        let l = &mut all[i].1;
        let k = l.iter().position(|x| *x == is).unwrap_or_else(|| {
            l.push(is);
            l.len() - 1
        });
        with_number(symbol, k)
    }

    /// The lines below a declaration.
    pub(super) fn lines(&self) -> String {
        let all = self.0.borrow();
        let lines = all.iter().flat_map(|(s, l)| l.iter().enumerate().map(move |(k, is)| (with_number(s, k), is)));
        lines.map(|(s, is)| format!("\n  {s} is {is}")).collect()
    }
}

fn with_number(symbol: &str, k: usize) -> String {
    let low = |d: char| char::from_u32('₀' as u32 + d as u32 - '0' as u32).expect("a digit");
    if k == 0 { symbol.into() } else { symbol.chars().chain((k + 1).to_string().chars().map(low)).collect() }
}

fn level(l: &Level) -> String {
    let (mut n, mut at) = (0, l);
    while let Level::Succ(a) = at {
        (n, at) = (n + 1, a);
    }
    match (at, n) {
        (Level::Zero, n) => n.to_string(),
        (l, 0) => super::level(l),
        (l, n) => format!("({}+{n})", super::level(l)),
    }
}

fn sort(l: &Level) -> (String, u8) {
    match l {
        Level::Zero => ("Prop".into(), MAX),
        Level::Succ(l) if matches!(**l, Level::Zero) => ("Type".into(), MAX),
        Level::Succ(l) => (format!("Type {}", level(l)), APP),
        l => (format!("Sort {}", level(l)), APP),
    }
}

/// A term that is being written.
struct Term<'a> {
    p: &'a Printer<'a>,
    symbols: &'a Symbols,
    nodes: &'a [Node],
    parts: &'a [Option<Part>],
    /// Of each node: whether it mentions the variable of the binder that it is directly below.
    used: &'a [bool],
    params: &'a [u64],
}

/// Terms with more nodes are shown only in full.
const MOST: usize = 3000;

/// For each node, whether variable 0 is free in it.
fn used(nodes: &[Node]) -> Vec<bool> {
    let mut free: Vec<std::collections::BTreeSet<u64>> = Vec::new();
    for n in nodes {
        let c = super::children(n);
        let binds = matches!(n, Node::Lam(..) | Node::Forall(..) | Node::Let(..));
        let mut vars = std::collections::BTreeSet::new();
        if let Node::BVar(i) = n {
            vars.insert(*i);
        }
        for (k, a) in c.iter().enumerate() {
            let under = u64::from(binds && k + 1 == c.len());
            vars.extend(free[*a].iter().filter_map(|i| i.checked_sub(under)));
        }
        free.push(vars);
    }
    free.iter().map(|v| v.contains(&0)).collect()
}

/// `e` in usual notation; None if it is too large. `full`: as in `super::parts`.
pub(super) fn usual(p: &Printer, e: &Expr, symbols: &Symbols, full: u64) -> Option<String> {
    let nodes = &e.nodes[..];
    if nodes.is_empty() || nodes.len() > MOST {
        return None;
    }
    let (parts, used) = (parts(nodes, full, &p.usual_parts), used(nodes));
    let write = |at: usize, params: &[u64]| {
        Term { p, symbols, nodes, parts: &parts, used: &used, params }.node(at, 0).0
    };
    let mut out = write(nodes.len() - 1, &[]);
    for (at, p) in parts.iter().enumerate() {
        if let Some(p) = p {
            let params = listed((0..p.free.len()).map(|k| format!("y{k}")).collect());
            out += &format!("\n      s{}{params} := {}", p.number, write(at, &p.free));
        }
    }
    Some(out)
}

impl Term<'_> {
    /// Child `c`, and how tightly its text binds: 0 if it takes all that follows it.
    fn any(&self, c: u32, bound: u64) -> (String, u8) {
        match self.parts.get(c as usize) {
            Some(Some(p)) => {
                let args = p.free.iter().map(|i| super::var(self.params, *i, bound)).collect();
                (format!("s{}{}", p.number, listed(args)), MAX)
            }
            _ => self.node(c as usize, bound),
        }
    }

    /// Child `c`, in parentheses if it binds less tightly than `least`.
    fn child(&self, c: u32, bound: u64, least: u8) -> String {
        let (s, prec) = self.any(c, bound);
        if prec < least { format!("({s})") } else { s }
    }

    /// The text of node `at`, below `bound` bound variables, and how tightly it binds.
    fn node(&self, at: usize, bound: u64) -> (String, u8) {
        let sub = |c: &u32, least| self.child(*c, bound, least);
        match &self.nodes[at] {
            Node::BVar(i) => (super::var(self.params, *i, bound), MAX),
            Node::Sort(l) => sort(l),
            Node::Const(n, _) => (self.constant(n), MAX),
            Node::App(..) => self.app(at as u32, bound),
            Node::Lam(..) => (self.binders(at, bound, "fun", " =>", |n| if let Node::Lam(t, b) = n { Some((*t, *b)) } else { None }), 0),
            Node::Forall(t, b) if !self.used[*b as usize] => {
                let (right, prec) = self.any(*b, bound + 1);
                match prec {
                    // `A → ∀ x, B`: the binder takes all that follows.
                    0 => (format!("{} → {right}", sub(t, 26)), 0),
                    1..25 => (format!("{} → ({right})", sub(t, 26)), 25),
                    _ => (format!("{} → {right}", sub(t, 26)), 25),
                }
            }
            Node::Forall(..) => {
                let next = |n: &Node| match n {
                    Node::Forall(t, b) if self.used[*b as usize] => Some((*t, *b)),
                    _ => None,
                };
                (self.binders(at, bound, "∀", ",", next), 0)
            }
            Node::Let(t, v, b, _) => {
                (format!("let x{bound} : {} := {}; {}", sub(t, 1), sub(v, 1), self.child(*b, bound + 1, 0)), 0)
            }
            Node::Lit(Literal::Nat(d)) => (format!("nat_lit {}", number(d)), APP),
            Node::Lit(Literal::Str(s)) => (format!("\"{}\"", text(s)), MAX),
            Node::Proj(s, i, x) => (format!("{}.proj[{i}] {}", self.p.global(s), sub(x, MAX)), APP),
        }
    }

    /// Node `c`, if it is written where it is used.
    fn at(&self, c: u32) -> Option<&Node> {
        if matches!(self.parts.get(c as usize), Some(Some(_))) { None } else { self.nodes.get(c as usize) }
    }

    /// `∀ x0 : A, b`, and `∀ (x0 : A) (x1 : B), b`.
    fn binders(&self, at: usize, bound: u64, open: &str, sep: &str, next: impl Fn(&Node) -> Option<(u32, u32)>) -> String {
        let (mut vars, mut at, mut bound) = (Vec::new(), at as u32, bound);
        while let Some((t, b)) = (if vars.is_empty() { self.nodes.get(at as usize) } else { self.at(at) }).and_then(&next) {
            vars.push(format!("x{bound} : {}", self.child(t, bound, 1)));
            (at, bound) = (b, bound + 1);
        }
        let vars = match &vars[..] {
            [v] => v.clone(),
            l => l.iter().map(|v| format!("({v})")).collect::<Vec<_>>().join(" "),
        };
        format!("{open} {vars}{sep} {}", self.child(at, bound, 0))
    }

    /// The name of a constant of the environment.
    fn name(&self, c: u32) -> Option<String> {
        match self.at(c)? {
            Node::Const(n, _) if self.p.number(n).is_none() => Some(super::name(n)),
            _ => None,
        }
    }

    fn constant(&self, n: &Name) -> String {
        let known = self.p.number(n).is_none().then(|| super::name(n));
        match TYPES.iter().find(|t| known.as_deref() == Some(t.0)) {
            Some(t) => t.1.into(),
            None => self.p.global(n),
        }
    }

    fn app(&self, at: u32, bound: u64) -> (String, u8) {
        let (mut head, mut args) = (at, Vec::new());
        while let Some(Node::App(f, a)) = if args.is_empty() { self.nodes.get(head as usize) } else { self.at(head) } {
            args.push(*a);
            head = *f;
        }
        args.reverse();
        let known = self.name(head);
        // The notation takes the first arguments; the others follow.
        let (first, n) = match known.as_deref().and_then(|n| self.notation(n, &args, bound)) {
            Some((s, prec, n)) if n == args.len() => return (s, prec),
            Some((s, prec, n)) => (if prec < MAX { format!("({s})") } else { s }, n),
            None => (self.child(head, bound, MAX), 0),
        };
        let rest = args[n..].iter().map(|a| self.child(*a, bound, MAX)).collect::<Vec<_>>();
        (format!("{first} {}", rest.join(" ")), APP)
    }

    /// A function `fun _ : ty => b`: its type and its body.
    fn function(&self, f: u32) -> Option<(u32, u32)> {
        if let Some(Node::Lam(t, b)) = self.at(f) { Some((*t, *b)) } else { None }
    }

    /// The constant `name` with `args`, if it has a notation: its text, how tightly it binds, and how many
    /// arguments it takes.
    fn notation(&self, name: &str, args: &[u32], bound: u64) -> Option<(String, u8, usize)> {
        let sub = |c: u32, least| self.child(c, bound, least);
        match (name, args) {
            // `OfNat.ofNat T 2 i`: the numeral 2.
            ("OfNat.ofNat", [t, n, i, ..]) => {
                let Some(Node::Lit(Literal::Nat(d))) = self.at(*n) else { return None };
                let d = number(d);
                if let (Some("Nat"), Some(Node::App(f, a))) = (self.name(*t).as_deref(), self.at(*i)) {
                    if a == n && self.name(*f).as_deref() == Some("instOfNatNat") {
                        return Some((d, MAX, 3));
                    }
                }
                let s = format!("({d} : {})", sub(*t, 1));
                return Some((self.symbols.write(&s, name, &sub(*i, 0)), MAX, 3));
            }
            ("ite", [_, c, _, a, b, ..]) => {
                return Some((format!("if {} then {} else {}", sub(*c, 1), sub(*a, 1), sub(*b, 1)), 0, 5));
            }
            ("Prod.mk", [_, _, a, b, ..]) => return Some((format!("({}, {})", sub(*a, 1), sub(*b, 1)), MAX, 4)),
            _ => {}
        }
        let (_, skip, instance, symbol, form) = TABLE.iter().find(|r| r.0 == name)?;
        let shown = match form {
            Infix(..) | Swapped(..) | Big => 2,
            Prefix(..) | Postfix | Binder | Set(_) | Cast => 1,
            Typed => 0,
        };
        let take = skip + shown;
        let show = args.get(*skip..take)?;
        let written = || match instance {
            None => symbol.to_string(),
            Some(i) => self.symbols.write(symbol, name, &sub(args[*i], 0)),
        };
        let (s, prec) = match form {
            Infix(l, r, p) => {
                let (a, b) = (sub(show[0], *l), sub(show[1], *r));
                (format!("{a} {} {b}", written()), *p)
            }
            Swapped(l, r, p) => {
                let (a, b) = (sub(show[1], *l), sub(show[0], *r));
                (format!("{a} {} {b}", written()), *p)
            }
            Prefix(a, p) => (format!("{}{}", written(), sub(show[0], *a)), *p),
            Postfix => (format!("{}{}", sub(show[0], MAX), written()), MAX),
            Binder => {
                // The type of the function is the first argument: a term has one table.
                let (t, b) = self.function(show[0]).filter(|f| f.0 == args[0])?;
                (format!("{symbol} x{bound} : {}, {}", sub(t, 1), self.child(b, bound + 1, 0)), 0)
            }
            Set(between) => {
                let (t, b) = self.function(show[0]).filter(|f| f.0 == args[0])?;
                (format!("{{x{bound} : {}{between}{}}}", sub(t, 1), self.child(b, bound + 1, 0)), MAX)
            }
            Big => {
                let (_, b) = self.function(show[1]).filter(|f| f.0 == args[0])?;
                let s = sub(show[0], 51);
                (format!("{} x{bound} ∈ {s}, {}", written(), self.child(b, bound + 1, 0)), 0)
            }
            Cast => (format!("({}{} : {})", written(), sub(show[0], MAX), sub(args[0], 1)), MAX),
            Typed if name == "List.nil" => (format!("({symbol} : List {})", sub(args[0], MAX)), MAX),
            Typed => (format!("({} : {})", written(), sub(args[0], 1)), MAX),
        };
        Some((s, prec, take))
    }
}

/// The notation is read back: a parser that knows Lean's precedences, and what this file's head says is left
/// out, finds the term again.
#[cfg(test)]
mod tests {
    use super::super::{bytes, numbers, terms, Texts, FULL};
    use super::*;
    use std::cell::Cell;
    use std::collections::{BTreeMap, HashMap};

    // ---- what a term says, without what the notation leaves out ----

    fn says(p: &Printer, nodes: &[Node], at: u32, bound: u64) -> String {
        let go = |c: u32| says(p, nodes, c, bound);
        let under = |c: u32| says(p, nodes, c, bound + 1);
        match &nodes[at as usize] {
            Node::BVar(i) => format!("x{}", bound - 1 - i),
            Node::Sort(l) => sort(l).0.replace(' ', "_"),
            Node::Const(n, _) => p.global(n),
            Node::Lam(t, b) => format!("(fun x{bound} {} {})", go(*t), under(*b)),
            Node::Forall(t, b) if used(nodes)[*b as usize] => format!("(∀ x{bound} {} {})", go(*t), under(*b)),
            Node::Forall(t, b) => format!("(→ {} {})", go(*t), under(*b)),
            Node::Let(t, v, b, _) => format!("(let x{bound} {} {} {})", go(*t), go(*v), under(*b)),
            Node::Lit(Literal::Nat(d)) => format!("(nat_lit {})", number(d)),
            Node::Lit(Literal::Str(s)) => format!("\"{}\"", text(s)),
            Node::Proj(s, i, x) => format!("({}.proj[{i}] {})", p.global(s), go(*x)),
            Node::App(..) => {
                let (mut head, mut args) = (at, vec![]);
                while let Node::App(f, a) = &nodes[head as usize] {
                    args.insert(0, *a);
                    head = *f;
                }
                let name = match &nodes[head as usize] {
                    Node::Const(n, _) if p.number(n).is_none() => super::super::name(n),
                    _ => String::new(),
                };
                let over = |first: String, n: usize| match &args[n..] {
                    [] => first,
                    l => format!("(@ {first} {})", l.iter().map(|a| go(*a)).collect::<Vec<_>>().join(" ")),
                };
                let lam = |f: u32, t: u32| match &nodes[f as usize] {
                    Node::Lam(u, b) if *u == t => Some(under(*b)),
                    _ => None,
                };
                let a = |i: usize| go(args[i]);
                match name.as_str() {
                    "ite" if args.len() >= 5 => return over(format!("(ite {} {} {})", a(1), a(3), a(4)), 5),
                    "Prod.mk" if args.len() >= 4 => return over(format!("(Prod.mk {} {})", a(2), a(3)), 4),
                    "OfNat.ofNat" if args.len() >= 3 => {
                        if let Node::Lit(Literal::Nat(d)) = &nodes[args[1] as usize] {
                            // The numerals of `Nat` say all in one word.
                            let usual = a(0) == "Nat" && a(2) == format!("(@ instOfNatNat {})", a(1));
                            let d = number(d);
                            return over(if usual { d } else { format!("(OfNat.ofNat {} {d} {})", a(2), a(0)) }, 3);
                        }
                    }
                    _ => {}
                }
                let row = TABLE.iter().find(|r| r.0 == name).and_then(|(_, skip, inst, _, form)| {
                    let shown = match form {
                        Infix(..) | Swapped(..) | Big => 2,
                        Typed => 0,
                        _ => 1,
                    };
                    let x = args.get(*skip..skip + shown)?;
                    let says = match form {
                        Infix(..) => vec![go(x[0]), go(x[1])],
                        Swapped(..) => vec![go(x[1]), go(x[0])],
                        Prefix(..) | Postfix => vec![go(x[0])],
                        Binder | Set(_) => vec![format!("x{bound}"), a(0), lam(x[0], args[0])?],
                        Big => vec![format!("x{bound}"), go(x[0]), lam(x[1], args[0])?],
                        Cast => vec![go(x[0]), a(0)],
                        Typed => vec![a(0)],
                    };
                    let inst = inst.map(|i| a(i) + " ").unwrap_or_default();
                    Some(over(format!("({name} {inst}{})", says.join(" ")), skip + shown))
                });
                row.unwrap_or_else(|| over(go(head), 0))
            }
        }
    }

    // ---- the parser ----

    fn low(c: char) -> bool {
        ('₀'..='₉').contains(&c)
    }

    fn tokens(s: &str) -> Vec<String> {
        let c: Vec<char> = s.chars().collect();
        let (mut out, mut i) = (Vec::<String>::new(), 0);
        let digits = |mut i: usize| {
            while c.get(i).is_some_and(|c| low(*c)) {
                i += 1;
            }
            i
        };
        while i < c.len() {
            let from = i;
            if c[i].is_whitespace() {
                i += 1;
                continue;
            } else if c[i] == '"' {
                i += 1;
                while c[i] != '"' {
                    i += if c[i] == '\\' { 2 } else { 1 };
                }
                i += 1;
            } else if "(){},;".contains(c[i]) {
                i = digits(i + 1);
            } else {
                let mut quoted = false;
                while i < c.len() && (quoted || !(c[i].is_whitespace() || "(){},;".contains(c[i]))) {
                    quoted = if c[i] == '«' { true } else if c[i] == '»' { false } else { quoted };
                    i += 1;
                    // `¬p`, `-x`, `↑n`, and `x⁻¹`.
                    if i == from + 1 && "¬-↑".contains(c[from]) {
                        i = digits(i);
                        break;
                    }
                    if c.get(i) == Some(&'⁻') {
                        break;
                    }
                }
                if c[from] == '⁻' {
                    i = digits(from + 2);
                }
            }
            out.push(c[from..i].iter().collect());
        }
        out
    }

    struct Parser<'a> {
        t: Vec<String>,
        at: usize,
        /// The lines below the declaration: `symbol is NAME with INSTANCE`.
        is: &'a HashMap<(bool, String), (String, String)>,
    }

    impl Parser<'_> {
        fn peek(&self) -> &str {
            self.t.get(self.at).map_or("", |s| s)
        }
        fn next(&mut self) -> String {
            self.at += 1;
            self.t[self.at - 1].clone()
        }
        fn eat(&mut self, s: &str) {
            assert_eq!(self.next(), s, "in {:?}", self.t.join(" "));
        }
        /// The constant and the instance of a symbol; `neg`: before its argument.
        fn meaning(&self, s: &str, neg: bool) -> String {
            if let Some((name, i)) = self.is.get(&(neg && s.starts_with('-'), s.into())) {
                return format!("{name} {} ", parse(i, self.is));
            }
            TABLE.iter().find(|r| r.3 == s && r.2.is_none()).unwrap_or_else(|| panic!("{s}")).0.to_string() + " "
        }
        fn binders(&mut self, open: &str, end: &str) -> String {
            let mut vars = vec![];
            if self.peek() == "(" {
                while self.peek() == "(" {
                    self.eat("(");
                    let x = self.next();
                    self.eat(":");
                    vars.push((x, self.expr(0)));
                    self.eat(")");
                }
            } else {
                let x = self.next();
                self.eat(":");
                vars.push((x, self.expr(0)));
            }
            self.eat(end);
            let body = self.expr(0);
            vars.iter().rev().fold(body, |b, (x, t)| format!("({open} {x} {t} {b})"))
        }
        fn atom(&mut self) -> Option<String> {
            let s = self.peek().to_string();
            let types = TYPES.iter().find(|t| t.1 == s);
            let infix = |s: &str| TABLE.iter().any(|r| matches!(r.4, Infix(..) | Swapped(..)) && r.3 == s.trim_end_matches(low));
            let stop = ["", ",", ":", ":=", ";", ")", "}", "=>", "→", "then", "else", "|", "//", "∀", "fun", "let", "if"];
            if stop.contains(&s.as_str()) || infix(&s) || s.starts_with([')', '¬', '-', '∃', '∑', '∏', '⁻']) {
                return None;
            }
            self.at += 1;
            let mut x = match s.as_str() {
                "(" => {
                    let inner = self.typed();
                    let close = self.next();
                    let k = close.strip_prefix(')').unwrap().to_string();
                    match inner {
                        // `(2 : T)₂`: the lines have the whole text.
                        Err((n, t, from)) => {
                            let whole = format!("({n} : {}){k}", self.t[from..self.at - 1].join(" "));
                            let key = self.is.keys().find(|x| tokens(&x.1).join(" ") == tokens(&whole).join(" "));
                            let (_, i) = &self.is[key.unwrap_or_else(|| panic!("{whole}"))];
                            format!("(OfNat.ofNat {} {n} {t})", parse(i, self.is))
                        }
                        Ok(s) => s,
                    }
                }
                "{" => {
                    let (x, _) = (self.next(), self.eat(":"));
                    let t = self.expr(0);
                    let name = if self.next() == "|" { "setOf" } else { "Subtype" };
                    let b = self.expr(0);
                    self.eat("}");
                    format!("({name} {x} {t} {b})")
                }
                "nat_lit" => return Some(format!("(nat_lit {})", self.next())),
                s if s.contains(".proj[") => return Some(format!("({s} {})", self.atom().unwrap())),
                s => types.map_or(s, |t| t.0).into(),
            };
            while self.peek().starts_with('⁻') {
                let s = self.next();
                x = format!("({}{x})", self.meaning(&s, false));
            }
            Some(x)
        }
        /// What is in parentheses; a numeral with a type is an error: its text, its type, and where that starts.
        fn typed(&mut self) -> Result<String, (String, String, usize)> {
            let s = self.peek().to_string();
            if s.starts_with(['↑', '∅']) || s == "[]" {
                self.at += 1;
                let a = if s.starts_with('↑') { self.atom().unwrap() + " " } else { String::new() };
                self.eat(":");
                if s == "[]" {
                    self.eat("List");
                    return Ok(format!("(List.nil {})", self.atom().unwrap()));
                }
                let m = self.meaning(&s, false);
                return Ok(format!("({m}{a}{})", self.expr(0)));
            }
            let a = self.expr(0);
            match self.peek() {
                ":" => {
                    self.at += 1;
                    let from = self.at;
                    Err((a, self.expr(0), from))
                }
                "," => {
                    self.at += 1;
                    Ok(format!("(Prod.mk {a} {})", self.expr(0)))
                }
                _ => Ok(a),
            }
        }
        fn expr(&mut self, least: u8) -> String {
            let s = self.peek().to_string();
            let mut left = match s.as_str() {
                "∀" | "fun" => {
                    self.at += 1;
                    return self.binders(&s, if s == "∀" { "," } else { "=>" });
                }
                "∃" | "∃!" => {
                    self.at += 1;
                    return self.binders(if s == "∃" { "Exists" } else { "ExistsUnique" }, ",");
                }
                "let" => {
                    self.at += 1;
                    let (x, _) = (self.next(), self.eat(":"));
                    let t = self.expr(0);
                    self.eat(":=");
                    let v = self.expr(0);
                    self.eat(";");
                    return format!("(let {x} {t} {v} {})", self.expr(0));
                }
                "if" => {
                    self.at += 1;
                    let c = self.expr(0);
                    self.eat("then");
                    let a = self.expr(0);
                    self.eat("else");
                    return format!("(ite {c} {a} {})", self.expr(0));
                }
                _ if s.starts_with(['∑', '∏']) => {
                    self.at += 1;
                    let (x, _) = (self.next(), self.eat("∈"));
                    let set = self.expr(51);
                    self.eat(",");
                    return format!("({}{x} {set} {})", self.meaning(&s, false), self.expr(0));
                }
                _ if s.starts_with(['¬', '-']) => {
                    self.at += 1;
                    let a = self.expr(if s.starts_with('¬') { 40 } else { 75 });
                    format!("({}{a})", self.meaning(&s, true))
                }
                // A sort takes no arguments, so this is a level: a word, or `(…)`.
                "Type" | "Sort" if self.t.get(self.at + 1).is_some_and(|t| t != "then" && t != "else" && t.starts_with(|c: char| c == '(' || c.is_alphanumeric())) => {
                    self.at += 1;
                    let mut l = self.next();
                    while l.matches('(').count() > l.matches(')').count() {
                        l += &format!("_{}", self.next());
                    }
                    format!("{s}_{}", l.replace("(_", "(").replace("_)", ")"))
                }
                _ => {
                    let f = self.atom().unwrap_or_else(|| panic!("{:?} at {}", self.t.join(" "), self.at));
                    let mut args = vec![];
                    while let Some(a) = self.atom() {
                        args.push(a);
                    }
                    if args.is_empty() { f } else { format!("(@ {f} {})", args.join(" ")) }
                }
            };
            loop {
                let s = self.peek().to_string();
                if s == "→" && least <= 25 {
                    self.at += 1;
                    left = format!("(→ {left} {})", self.expr(25));
                    continue;
                }
                let bare = s.trim_end_matches(low);
                let row = TABLE.iter().find(|r| matches!(r.4, Infix(..) | Swapped(..)) && r.3 == bare);
                let Some((.., Infix(_, r, p) | Swapped(_, r, p))) = row else { return left };
                if *p < least {
                    return left;
                }
                self.at += 1;
                let right = self.expr(*r);
                left = format!("({}{left} {right})", self.meaning(&s, false));
            }
        }
    }

    fn parse(s: &str, is: &HashMap<(bool, String), (String, String)>) -> String {
        let mut p = Parser { t: tokens(s), at: 0, is };
        let out = p.expr(0);
        assert_eq!(p.at, p.t.len(), "{s}");
        out
    }

    /// Write the term, read it, and compare. (Each term is written whole: `full` has no limit.)
    fn round(p: &Printer, e: &Expr) -> Option<String> {
        let symbols = Symbols::default();
        let s = usual(p, e, &symbols, u64::MAX)?;
        if s.contains(" := ") && s.contains("\n      s") {
            return None; // Deeper than `HEIGHT`.
        }
        let lines = symbols.lines();
        let line = |l: &str| {
            let (s, is) = l.trim().split_once(" is ").unwrap();
            let (name, i) = is.split_once(" with ").unwrap();
            ((name == "Neg.neg", s.to_string()), (name.to_string(), i.to_string()))
        };
        let is = lines.lines().filter(|l| !l.is_empty()).map(line).collect();
        assert_eq!(parse(&s, &is), says(p, &e.nodes, e.nodes.len() as u32 - 1, 0), "{s}{lines}");
        Some(s)
    }

    fn printer(texts: &Texts, numbers: BTreeMap<Vec<u8>, usize>) -> Printer<'_> {
        Printer { texts, numbers, parts: Cell::new(0), usual_parts: Cell::new(0) }
    }

    fn name(s: &str) -> Name {
        s.split('.').fold(Name::Anonymous, |p, s| Name::Str(Box::new(p), s.into()))
    }

    /// Random terms. They have no meaning, but each form in each place.
    struct Random {
        state: u64,
        nodes: Vec<Node>,
        seen: HashMap<Vec<u8>, u32>,
    }

    impl Random {
        fn pick(&mut self, n: usize) -> usize {
            self.state ^= self.state << 13;
            self.state ^= self.state >> 7;
            self.state ^= self.state << 17;
            (self.state >> 20) as usize % n
        }
        fn add(&mut self, n: Node) -> u32 {
            let next = self.nodes.len() as u32;
            let i = *self.seen.entry(postcard::to_allocvec(&n).unwrap()).or_insert(next);
            if i == next {
                self.nodes.push(n);
            }
            i
        }
        fn apply(&mut self, f: &str, args: Vec<u32>) -> u32 {
            let f = self.add(Node::Const(name(f), vec![]));
            args.into_iter().fold(f, |f, a| self.add(Node::App(f, a)))
        }
        fn term(&mut self, depth: u32, bound: u64) -> u32 {
            let small = depth == 0;
            match self.pick(if small { 6 } else { 24 }) {
                0 | 1 if bound > 0 => {
                    let i = self.pick(bound as usize) as u64;
                    self.add(Node::BVar(i))
                }
                0..=2 => {
                    let c = ["a", "h₁", "Nat", "Real", "Own", "HAdd.hAdd", "x1", "a b"][self.pick(8)];
                    self.add(Node::Const(name(c), vec![]))
                }
                3 => self.add(Node::Lit(Literal::Nat(vec![7]))),
                4 => self.add(Node::Lit(Literal::Str(b"s \") + (".to_vec()))),
                5 => {
                    let l = [Level::Zero, Level::Succ(Box::new(Level::Zero)), Level::Succ(Box::new(Level::Succ(Box::new(Level::Zero))))];
                    let l = l[self.pick(3)].clone();
                    self.add(Node::Sort(l))
                }
                6 => {
                    let (t, b) = (self.term(depth - 1, bound), self.term(depth - 1, bound + 1));
                    self.add(Node::Lam(t, b))
                }
                7 | 8 => {
                    let (t, b) = (self.term(depth - 1, bound), self.term(depth - 1, bound + 1));
                    self.add(Node::Forall(t, b))
                }
                9 => {
                    let (t, v) = (self.term(depth - 1, bound), self.term(depth - 1, bound));
                    let b = self.term(depth - 1, bound + 1);
                    self.add(Node::Let(t, v, b, false))
                }
                10 => {
                    let x = self.term(depth - 1, bound);
                    self.add(Node::Proj(name("Own"), 1, x))
                }
                11 => {
                    let (f, a) = (self.term(depth - 1, bound), self.term(depth - 1, bound));
                    // Kernels accept no sort, and no literal, as a function.
                    let ok = !matches!(self.nodes[f as usize], Node::Sort(_));
                    if ok { self.add(Node::App(f, a)) } else { f }
                }
                12 => {
                    let n = self.add(Node::Lit(Literal::Nat(vec![5])));
                    let nat = self.pick(2) == 0;
                    let t = if nat { self.add(Node::Const(name("Nat"), vec![])) } else { self.term(depth - 1, bound) };
                    let i = if nat { self.apply("instOfNatNat", vec![n]) } else { self.term(depth - 1, bound) };
                    self.apply("OfNat.ofNat", vec![t, n, i])
                }
                k => {
                    let extra = self.pick(8) / 7;
                    let special = [("ite", 5), ("Prod.mk", 4)];
                    if k == 13 {
                        let (f, n) = special[self.pick(2)];
                        let args = (0..n + extra).map(|_| self.term(depth - 1, bound)).collect();
                        return self.apply(f, args);
                    }
                    let i = self.pick(TABLE.len());
                    let (f, skip, _, _, form) = &TABLE[i];
                    let shown = match form {
                        Infix(..) | Swapped(..) | Big => 2,
                        Typed => 0,
                        _ => 1,
                    };
                    let mut args: Vec<_> = (0..skip + shown).map(|_| self.term(depth - 1, bound)).collect();
                    if matches!(form, Binder | Set(_) | Big) && self.pick(5) > 0 {
                        let b = self.term(depth - 1, bound + 1);
                        *args.last_mut().unwrap() = self.add(Node::Lam(args[0], b));
                    }
                    for _ in 0..extra {
                        args.push(self.term(depth - 1, bound));
                    }
                    // Sometimes, too few.
                    if self.pick(10) == 0 {
                        args.pop();
                    }
                    self.apply(f, args)
                }
            }
        }
    }

    #[test]
    fn random_terms_read_back() {
        // Two names are the owner's: one has a notation in the environment.
        let own = [("Own", 1), ("GT.gt", 2)].map(|(s, i)| (bytes(&name(s)), i)).into_iter().collect();
        let (texts, mut state, mut seen) = (Texts::new(), 0x9e37_79b9_7f4a_7c15, String::new());
        let p = printer(&texts, own);
        for i in 0..60_000 {
            let mut r = Random { state, nodes: vec![], seen: HashMap::new() };
            let root = r.term(2 + i % 4, 0);
            state = r.state;
            // The root is last, as in a table.
            r.nodes.truncate(root as usize + 1);
            seen += &round(&p, &Expr { nodes: r.nodes }).unwrap_or_default();
        }
        for (name, .., symbol, _) in TABLE {
            assert!(seen.contains(symbol) || *name == "GT.gt", "{name}");
        }
        assert!(seen.contains("GT.gt†2 ") && !seen.contains(" > "));
    }

    #[test]
    fn published_terms_read_back() {
        let mut count = 0;
        for f in ["irrational-power", "soundness", "simple-auth"] {
            let f = format!("{}/../examples/{f}.margin", env!("CARGO_MANIFEST_DIR"));
            let file = std::fs::read(f).unwrap();
            let published: crate::Published = postcard::from_bytes(crate::file::split(&file).unwrap().1).unwrap();
            let texts = Texts::new();
            let p = printer(&texts, numbers(&published.leaves));
            // Not those that are too long as trees.
            let short = |e: &&Expr| p.term(&e.nodes, FULL).len() < 20_000 && parts(&e.nodes, FULL, &Cell::new(0)).iter().all(|p| p.is_none());
            count += published.leaves.iter().flat_map(|x| terms(&x.decl)).filter(short).filter_map(|e| round(&p, e)).count();
        }
        assert!(count > 500, "{count}");
    }

    #[test]
    fn as_a_person_reads_it() {
        let texts = Texts::new();
        let p = printer(&texts, [(bytes(&name("odd")), 1)].into());
        let c = |s: &str| Node::Const(name(s), vec![]);
        // `x + y = 2`, with the owner's `odd` for the `+` on the left, and then another.
        let nodes = vec![
            c("Nat"), c("HAdd.hAdd"), c("odd"), c("usual"), Node::Lit(Literal::Nat(vec![2])), c("a"), // 5
            Node::App(1, 0), Node::App(6, 0), Node::App(7, 0), Node::App(8, 2), Node::App(8, 3), // 10
            Node::App(9, 5), Node::App(11, 5), Node::App(10, 12), Node::App(13, 4), // 14: (a + a) +₂ 2
            c("Eq"), Node::App(15, 0), Node::App(16, 14), Node::App(17, 5),
        ];
        let symbols = Symbols::default();
        assert_eq!(usual(&p, &Expr { nodes }, &symbols, FULL).unwrap(), "a + a +₂ nat_lit 2 = a");
        assert_eq!(symbols.lines(), "\n  + is HAdd.hAdd with odd†1\n  +₂ is HAdd.hAdd with usual");
    }
}
