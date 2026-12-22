//! The bytes of the protocol (`docs/protocol.md`, "Formats"): each function adds the
//! encoding of a value to `out`. There is no decoder: nothing the core decides rests on one.
use crate::ce::{BinderInfo, ConstVal, Ctor, Decl, Expr, Hints, IndType, Level, Literal, Name};
use crate::ce::{Safety, StmtKind};
use crate::data::{Journal, Use};
use alloc::vec::Vec;

pub type Digest = [u8; 32];

/// A kernel ID.
#[cfg_attr(feature = "serde", derive(Clone, serde::Serialize, serde::Deserialize))]
pub struct KernelId {
    pub name: Vec<u8>,
    pub version: Vec<u8>,
    pub source: [u8; 20],
    pub patches: Digest,
    pub config: Digest,
}

// Primitives.

/// `uvar`: seven bits in each byte, low bits first.
pub fn uvar(n: u64, out: &mut Vec<u8>) {
    if n < 128 {
        out.push(n as u8);
    } else {
        out.push((n % 128 + 128) as u8);
        uvar(n / 128, out);
    }
}

pub fn u32_le(n: u32, out: &mut Vec<u8>) {
    out.push((n % 256) as u8);
    out.push((n / 256 % 256) as u8);
    out.push((n / 65536 % 256) as u8);
    out.push((n / 16777216) as u8);
}

pub fn boolean(b: bool, out: &mut Vec<u8>) {
    out.push(if b { 1 } else { 0 });
}

/// `str` and `list u8`: the length, then the bytes.
pub fn bytes(s: &[u8], out: &mut Vec<u8>) {
    uvar(s.len() as u64, out);
    out.extend_from_slice(s);
}

pub fn digest(d: &Digest, out: &mut Vec<u8>) {
    out.extend_from_slice(d);
}

// Names and expressions.

pub fn name(n: &Name, out: &mut Vec<u8>) {
    match n {
        Name::Anonymous => out.push(0),
        Name::Str(p, s) => {
            out.push(1);
            name(p, out);
            bytes(s, out);
        }
        Name::Num(p, i) => {
            out.push(2);
            name(p, out);
            uvar(*i, out);
        }
    }
}

pub fn names(l: &[Name], out: &mut Vec<u8>) {
    uvar(l.len() as u64, out);
    let mut i = 0;
    while i < l.len() {
        name(&l[i], out);
        i += 1;
    }
}

pub fn level(l: &Level, out: &mut Vec<u8>) {
    match l {
        Level::Zero => out.push(0),
        Level::Succ(a) => {
            out.push(1);
            level(a, out);
        }
        Level::Max(a, b) => {
            out.push(2);
            level(a, out);
            level(b, out);
        }
        Level::IMax(a, b) => {
            out.push(3);
            level(a, out);
            level(b, out);
        }
        Level::Param(n) => {
            out.push(4);
            name(n, out);
        }
    }
}

pub fn levels(l: &[Level], out: &mut Vec<u8>) {
    uvar(l.len() as u64, out);
    let mut i = 0;
    while i < l.len() {
        level(&l[i], out);
        i += 1;
    }
}

pub fn binder_info(b: &BinderInfo, out: &mut Vec<u8>) {
    match b {
        BinderInfo::Default => out.push(0),
        BinderInfo::Implicit => out.push(1),
        BinderInfo::StrictImplicit => out.push(2),
        BinderInfo::InstImplicit => out.push(3),
    }
}

pub fn literal(l: &Literal, out: &mut Vec<u8>) {
    match l {
        Literal::Nat(n) => {
            out.push(0);
            bytes(n, out);
        }
        Literal::Str(s) => {
            out.push(1);
            bytes(s, out);
        }
    }
}

pub fn expr(e: &Expr, out: &mut Vec<u8>) {
    match e {
        Expr::BVar(i) => {
            out.push(0);
            uvar(*i, out);
        }
        Expr::Sort(l) => {
            out.push(1);
            level(l, out);
        }
        Expr::Const(n, us) => {
            out.push(2);
            name(n, out);
            levels(us, out);
        }
        Expr::App(f, a) => {
            out.push(3);
            expr(f, out);
            expr(a, out);
        }
        Expr::Lam(n, t, b, bi) => {
            out.push(4);
            name(n, out);
            expr(t, out);
            expr(b, out);
            binder_info(bi, out);
        }
        Expr::Forall(n, t, b, bi) => {
            out.push(5);
            name(n, out);
            expr(t, out);
            expr(b, out);
            binder_info(bi, out);
        }
        Expr::Let(n, t, v, b, nondep) => {
            out.push(6);
            name(n, out);
            expr(t, out);
            expr(v, out);
            expr(b, out);
            boolean(*nondep, out);
        }
        Expr::Lit(l) => {
            out.push(7);
            literal(l, out);
        }
        Expr::Proj(s, i, x) => {
            out.push(8);
            name(s, out);
            uvar(*i, out);
            expr(x, out);
        }
    }
}

// Declarations.

pub fn const_val(c: &ConstVal, out: &mut Vec<u8>) {
    name(&c.name, out);
    names(&c.lparams, out);
    expr(&c.ty, out);
}

pub fn hints(h: &Hints, out: &mut Vec<u8>) {
    match h {
        Hints::Opaque => out.push(0),
        Hints::Abbrev => out.push(1),
        Hints::Regular(n) => {
            out.push(2);
            u32_le(*n, out);
        }
    }
}

pub fn safety(s: &Safety, out: &mut Vec<u8>) {
    match s {
        Safety::Safe => out.push(0),
        Safety::Unsafe => out.push(1),
        Safety::Partial => out.push(2),
    }
}

pub fn ctors(l: &[Ctor], out: &mut Vec<u8>) {
    uvar(l.len() as u64, out);
    let mut i = 0;
    while i < l.len() {
        name(&l[i].name, out);
        expr(&l[i].ty, out);
        i += 1;
    }
}

pub fn ind_types(l: &[IndType], out: &mut Vec<u8>) {
    uvar(l.len() as u64, out);
    let mut i = 0;
    while i < l.len() {
        name(&l[i].name, out);
        expr(&l[i].ty, out);
        ctors(&l[i].ctors, out);
        i += 1;
    }
}

/// The statement form of kind `k` of the constant `c`.
pub fn statement(k: &StmtKind, c: &ConstVal, out: &mut Vec<u8>) {
    out.push(6);
    match k {
        StmtKind::Thm => out.push(0),
        StmtKind::Defn => out.push(1),
        StmtKind::Opaque => out.push(2),
    }
    const_val(c, out);
}

pub fn decl(d: &Decl, out: &mut Vec<u8>) {
    match d {
        Decl::Axiom(c, u) => {
            out.push(0);
            const_val(c, out);
            boolean(*u, out);
        }
        Decl::Defn(c, v, h, s, all) => {
            out.push(1);
            const_val(c, out);
            expr(v, out);
            hints(h, out);
            safety(s, out);
            names(all, out);
        }
        Decl::Thm(c, v, all) => {
            out.push(2);
            const_val(c, out);
            expr(v, out);
            names(all, out);
        }
        Decl::Opaque(c, v, u, all) => {
            out.push(3);
            const_val(c, out);
            expr(v, out);
            boolean(*u, out);
            names(all, out);
        }
        Decl::Quot => out.push(4),
        Decl::Induct(ls, n, types, u) => {
            out.push(5);
            names(ls, out);
            uvar(*n, out);
            ind_types(types, out);
            boolean(*u, out);
        }
        Decl::Stmt(k, c) => statement(k, c, out),
    }
}

/// `header(d)`: the statement form of a theorem, a safe definition or a safe opaque
/// constant; `d` itself otherwise.
pub fn header(d: &Decl, out: &mut Vec<u8>) {
    match d {
        Decl::Thm(c, _, _) => statement(&StmtKind::Thm, c, out),
        Decl::Defn(c, _, _, Safety::Safe, _) => statement(&StmtKind::Defn, c, out),
        Decl::Opaque(c, _, false, _) => statement(&StmtKind::Opaque, c, out),
        _ => decl(d, out),
    }
}

/// `entry(d)`: the statement form of a theorem; `d` itself otherwise.
pub fn entry(d: &Decl, out: &mut Vec<u8>) {
    match d {
        Decl::Thm(c, _, _) => statement(&StmtKind::Thm, c, out),
        _ => decl(d, out),
    }
}

// Journals. A module ID is a string.

pub fn kernel_id(k: &KernelId, out: &mut Vec<u8>) {
    bytes(&k.name, out);
    bytes(&k.version, out);
    out.extend_from_slice(&k.source);
    digest(&k.patches, out);
    digest(&k.config, out);
}

pub fn kernel_ids(l: &[KernelId], out: &mut Vec<u8>) {
    uvar(l.len() as u64, out);
    let mut i = 0;
    while i < l.len() {
        kernel_id(&l[i], out);
        i += 1;
    }
}

pub fn one_use(u: &Use<Digest, Vec<u8>>, out: &mut Vec<u8>) {
    digest(&u.iface, out);
    bytes(&u.module, out);
    digest(&u.owner, out);
}

pub fn uses(l: &[Use<Digest, Vec<u8>>], out: &mut Vec<u8>) {
    uvar(l.len() as u64, out);
    let mut i = 0;
    while i < l.len() {
        one_use(&l[i], out);
        i += 1;
    }
}

pub fn journal(j: &Journal<Digest, KernelId, Vec<u8>>, out: &mut Vec<u8>) {
    out.extend_from_slice(b"MJ1");
    digest(&j.self_id, out);
    kernel_ids(&j.kernels, out);
    digest(&j.env, out);
    digest(&j.owner, out);
    uses(&j.uses, out);
    bytes(&j.module, out);
    boolean(j.is_public, out);
    bytes(&j.note, out);
    digest(&j.iface, out);
    uvar(j.size as u64, out);
}
