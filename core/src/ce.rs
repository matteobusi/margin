//! Lean's names and declarations (`docs/protocol.md`, "CE"), and what the core asks of them.
//!
//! This is the Rust form of `model/MarginModel/Concrete/Formats/Draft/CE.lean`: the same
//! types, in the same order, with each term as its table (`Draft/Table.lean`). Text is the
//! bytes of its UTF-8 form; the natural number of a literal is its digits in base 256, low
//! first. A kernel's adapter refuses text that is not UTF-8 and numbers with a zero as the
//! last digit.
use alloc::boxed::Box;
use alloc::vec::Vec;

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Name {
    Anonymous,
    Str(Box<Name>, Vec<u8>),
    Num(Box<Name>, u64),
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Param(Name),
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Literal {
    Nat(Vec<u8>),
    Str(Vec<u8>),
}

/// A node of a term. A `u32` is a child: the place of an earlier node in the table.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Node {
    BVar(u64),
    Sort(Level),
    Const(Name, Vec<Level>),
    App(u32, u32),
    /// Type and body. (The names of bound variables and binder kinds are left out.)
    Lam(u32, u32),
    Forall(u32, u32),
    /// Type, value, body, and whether it is a `have`.
    Let(u32, u32, u32, bool),
    Lit(Literal),
    Proj(Name, u64, u32),
}

/// A term, as its table: each distinct subterm once, the term itself last. Only one table of
/// a term is accepted: see `table.rs`.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Expr {
    pub nodes: Vec<Node>,
}

/// What every constant has.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct ConstVal {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Safety {
    Safe,
    Unsafe,
    Partial,
}

#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct Ctor {
    pub name: Name,
    pub ty: Expr,
}

/// A type of an inductive block.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct IndType {
    pub name: Name,
    pub ty: Expr,
    pub ctors: Vec<Ctor>,
}

/// The kind that a statement form keeps.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum StmtKind {
    Thm,
    Defn,
    Opaque,
}

/// A declaration, or its statement form (`Stmt`). `Vec<Name>` in a definition, theorem or
/// opaque constant: the names of the mutual block it was written in. In `Induct`: the
/// universe parameters, the number of parameters, the types, whether it is `unsafe`.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub enum Decl {
    Axiom(ConstVal, bool),
    Defn(ConstVal, Expr, Hints, Safety),
    Thm(ConstVal, Expr),
    Opaque(ConstVal, Expr, bool),
    Quot,
    Induct(Vec<Name>, u64, Vec<IndType>, bool),
    Stmt(StmtKind, ConstVal),
}

// Names.

pub fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `a` comes before `b`: byte by byte, a proper prefix first.
pub fn bytes_lt(a: &[u8], b: &[u8]) -> bool {
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
        i += 1;
    }
    a.len() < b.len()
}

pub fn copy_bytes(a: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(a);
    out
}

pub fn name_eq(a: &Name, b: &Name) -> bool {
    match (a, b) {
        (Name::Anonymous, Name::Anonymous) => true,
        // The last component first: names often share a prefix.
        (Name::Str(p, s), Name::Str(q, t)) => bytes_eq(s, t) && name_eq(p, q),
        (Name::Num(p, i), Name::Num(q, j)) => *i == *j && name_eq(p, q),
        _ => false,
    }
}

/// An order of names, for `Input::index`: by the last component first, as in `name_eq`.
pub fn name_lt(a: &Name, b: &Name) -> bool {
    match (a, b) {
        (Name::Str(p, s), Name::Str(q, t)) => {
            if bytes_eq(s, t) {
                name_lt(p, q)
            } else {
                bytes_lt(s, t)
            }
        }
        (Name::Num(p, i), Name::Num(q, j)) => {
            if *i == *j {
                name_lt(p, q)
            } else {
                *i < *j
            }
        }
        (Name::Anonymous, Name::Str(..)) => true,
        (Name::Anonymous, Name::Num(..)) => true,
        (Name::Str(..), Name::Num(..)) => true,
        _ => false,
    }
}

pub fn copy_name(n: &Name) -> Name {
    match n {
        Name::Anonymous => Name::Anonymous,
        Name::Str(p, s) => Name::Str(Box::new(copy_name(p)), copy_bytes(s)),
        Name::Num(p, i) => Name::Num(Box::new(copy_name(p)), *i),
    }
}

/// The name `n.s`.
fn dot(n: Name, s: &[u8]) -> Name {
    Name::Str(Box::new(n), copy_bytes(s))
}

fn top(s: &[u8]) -> Name {
    dot(Name::Anonymous, s)
}

fn has_name(n: &Name, l: &[Name]) -> bool {
    let mut i = 0;
    while i < l.len() {
        if name_eq(n, &l[i]) {
            return true;
        }
        i += 1;
    }
    false
}

// What a declaration defines.

/// `key(d)`.
pub fn key(d: &Decl) -> Name {
    match d {
        Decl::Axiom(c, _) => copy_name(&c.name),
        Decl::Defn(c, _, _, _) => copy_name(&c.name),
        Decl::Thm(c, _) => copy_name(&c.name),
        Decl::Opaque(c, _, _) => copy_name(&c.name),
        Decl::Stmt(_, c) => copy_name(&c.name),
        Decl::Quot => top(b"Quot"),
        Decl::Induct(_, _, types, _) => {
            if types.len() == 0 {
                Name::Anonymous
            } else {
                copy_name(&types[0].name)
            }
        }
    }
}

fn add_type_names(types: &[IndType], out: &mut Vec<Name>) {
    let mut i = 0;
    while i < types.len() {
        out.push(copy_name(&types[i].name));
        i += 1;
    }
}

fn add_ctor_names(ctors: &[Ctor], out: &mut Vec<Name>) {
    let mut i = 0;
    while i < ctors.len() {
        out.push(copy_name(&ctors[i].name));
        i += 1;
    }
}

fn add_all_ctor_names(types: &[IndType], out: &mut Vec<Name>) {
    let mut i = 0;
    while i < types.len() {
        add_ctor_names(&types[i].ctors, out);
        i += 1;
    }
}

fn add_rec_names(types: &[IndType], out: &mut Vec<Name>) {
    let mut i = 0;
    while i < types.len() {
        out.push(dot(copy_name(&types[i].name), b"rec"));
        i += 1;
    }
}

/// `names(d)`: of a block (that is not nested), its types, their constructors, their
/// recursors.
pub fn names(d: &Decl) -> Vec<Name> {
    let mut out = Vec::new();
    match d {
        Decl::Quot => {
            out.push(top(b"Quot"));
            out.push(dot(top(b"Quot"), b"mk"));
            out.push(dot(top(b"Quot"), b"lift"));
            out.push(dot(top(b"Quot"), b"ind"));
        }
        Decl::Induct(_, _, types, _) => {
            add_type_names(types, &mut out);
            add_all_ctor_names(types, &mut out);
            add_rec_names(types, &mut out);
        }
        _ => out.push(key(d)),
    }
    out
}

// What a declaration mentions.

/// Add `n` to `out`, if it is not there.
fn add_name(n: &Name, out: &mut Vec<Name>) {
    if !has_name(n, out) {
        out.push(copy_name(n));
    }
}

/// Add the names in a node: a constant, the structure of a projection, the type of a literal.
fn add_node_refs(n: &Node, out: &mut Vec<Name>) {
    match n {
        Node::Const(n, _) => add_name(n, out),
        Node::Lit(Literal::Nat(_)) => add_name(&top(b"Nat"), out),
        Node::Lit(Literal::Str(_)) => add_name(&top(b"String"), out),
        Node::Proj(s, _, _) => add_name(s, out),
        _ => {}
    }
}

/// Add the names that `e` mentions: those in its nodes.
pub fn add_refs(e: &Expr, out: &mut Vec<Name>) {
    let mut i = 0;
    while i < e.nodes.len() {
        add_node_refs(&e.nodes[i], out);
        i += 1;
    }
}

fn add_ctor_refs(ctors: &[Ctor], out: &mut Vec<Name>) {
    let mut i = 0;
    while i < ctors.len() {
        add_refs(&ctors[i].ty, out);
        i += 1;
    }
}

fn add_type_refs(types: &[IndType], out: &mut Vec<Name>) {
    let mut i = 0;
    while i < types.len() {
        add_refs(&types[i].ty, out);
        add_ctor_refs(&types[i].ctors, out);
        i += 1;
    }
}

/// The names of `l` that are not in `own`.
fn without(l: &[Name], own: &[Name]) -> Vec<Name> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < l.len() {
        if !has_name(&l[i], own) {
            out.push(copy_name(&l[i]));
        }
        i += 1;
    }
    out
}

/// `refs(d)`, each name once: in its type, value and proof; for a block, without its own
/// names; for `Quot`, `Eq`.
pub fn refs(d: &Decl) -> Vec<Name> {
    let mut out = Vec::new();
    match d {
        Decl::Axiom(c, _) => add_refs(&c.ty, &mut out),
        Decl::Stmt(_, c) => add_refs(&c.ty, &mut out),
        Decl::Defn(c, v, _, _) => {
            add_refs(&c.ty, &mut out);
            add_refs(v, &mut out);
        }
        Decl::Thm(c, v) => {
            add_refs(&c.ty, &mut out);
            add_refs(v, &mut out);
        }
        Decl::Opaque(c, v, _) => {
            add_refs(&c.ty, &mut out);
            add_refs(v, &mut out);
        }
        Decl::Quot => out.push(top(b"Eq")),
        Decl::Induct(_, _, types, _) => {
            add_type_refs(types, &mut out);
            return without(&out, &names(d));
        }
    }
    out
}

// What kind of declaration it is.

pub fn is_statement(d: &Decl) -> bool {
    match d {
        Decl::Stmt(_, _) => true,
        _ => false,
    }
}

pub fn is_safe(d: &Decl) -> bool {
    match d {
        Decl::Axiom(_, u) => !*u,
        Decl::Opaque(_, _, u) => !*u,
        Decl::Induct(_, _, _, u) => !*u,
        Decl::Defn(_, _, _, Safety::Safe) => true,
        Decl::Defn(_, _, _, _) => false,
        _ => true,
    }
}

/// `userKinds`: a safe definition, theorem, opaque constant or inductive block. (A nested
/// block has more names than `names`: the kernel adapter refuses it.)
pub fn is_module_kind(d: &Decl) -> bool {
    match d {
        Decl::Axiom(_, _) => false,
        Decl::Stmt(_, _) => false,
        Decl::Quot => false,
        _ => is_safe(d),
    }
}

// Names the protocol fixes.

/// `Ax`.
pub fn allowed_axioms() -> Vec<Name> {
    let mut out = Vec::new();
    out.push(top(b"propext"));
    out.push(dot(top(b"Quot"), b"sound"));
    out.push(dot(top(b"Classical"), b"choice"));
    out
}

/// The built-in names of nanoda (K3): the names it computes with or treats specially.
pub fn builtin_names() -> Vec<Name> {
    let mut out = Vec::new();
    out.push(top(b"eagerReduce"));
    out.push(top(b"Quot"));
    out.push(dot(top(b"Quot"), b"mk"));
    out.push(dot(top(b"Quot"), b"lift"));
    out.push(dot(top(b"Quot"), b"ind"));
    out.push(top(b"String"));
    out.push(dot(top(b"String"), b"ofList"));
    out.push(top(b"Char"));
    out.push(dot(top(b"Char"), b"ofNat"));
    out.push(top(b"List"));
    out.push(dot(top(b"List"), b"nil"));
    out.push(dot(top(b"List"), b"cons"));
    out.push(top(b"Bool"));
    out.push(dot(top(b"Bool"), b"true"));
    out.push(dot(top(b"Bool"), b"false"));
    out.push(top(b"Nat"));
    out.push(dot(top(b"Nat"), b"zero"));
    out.push(dot(top(b"Nat"), b"succ"));
    out.push(dot(top(b"Nat"), b"add"));
    out.push(dot(top(b"Nat"), b"sub"));
    out.push(dot(top(b"Nat"), b"mul"));
    out.push(dot(top(b"Nat"), b"pow"));
    out.push(dot(top(b"Nat"), b"mod"));
    out.push(dot(top(b"Nat"), b"div"));
    out.push(dot(top(b"Nat"), b"beq"));
    out.push(dot(top(b"Nat"), b"ble"));
    out.push(dot(top(b"Nat"), b"gcd"));
    out.push(dot(top(b"Nat"), b"xor"));
    out.push(dot(top(b"Nat"), b"land"));
    out.push(dot(top(b"Nat"), b"lor"));
    out.push(dot(top(b"Nat"), b"shiftLeft"));
    out.push(dot(top(b"Nat"), b"shiftRight"));
    out
}
