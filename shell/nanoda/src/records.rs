//! Declarations in CE as nanoda's export records. nanoda wants each name, level and expression
//! once, before its first use; so equal ones are given one number. A term stays a table: each
//! node becomes one record.
use margin_core::ce::{self, name_eq, ConstVal, Decl, Expr, Hints, IndType, Level, Literal, Name, Node};
use nanoda_lib::env::ReducibilityHint;
use nanoda_lib::expr::BinderStyle;
use nanoda_lib::parser::{
    BackRef, Constructor, DefinitionSafety, ExportJsonObject, ExportJsonVal as V, IndInfo, QuotKind,
    Recursor, RecursorRule,
};
use num_bigint::BigUint;
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::HashMap;

/// What CE does not hold and nanoda derives again.
#[derive(Clone, Serialize, Deserialize)]
pub enum Hint {
    /// The universe parameters and types of `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`.
    Quot(Vec<(Vec<Name>, Expr)>),
    Block(BlockHint),
}

#[derive(Clone, Serialize, Deserialize)]
pub struct BlockHint {
    pub types: Vec<TypeHint>,
    /// The number of fields of each constructor.
    pub fields: Vec<u16>,
    pub recs: Vec<RecHint>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct TypeHint {
    pub indices: u16,
    pub is_rec: bool,
    pub nested: u16,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct RecHint {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub params: u16,
    pub indices: u16,
    pub motives: u16,
    pub minors: u16,
    pub rules: Vec<RuleHint>,
    pub k: bool,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct RuleHint {
    pub ctor: Name,
    pub fields: u16,
    pub rhs: Expr,
}

/// A node, with nanoda's numbers for its parts.
#[derive(PartialEq, Eq, Hash, Clone)]
enum ExprNode<'a> {
    BVar(u16),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32, bool),
    Nat(&'a [u8]),
    Str(&'a str),
    Proj(u32, usize, u32),
}

/// The part of a name after its prefix; the key of a level.
#[derive(PartialEq, Eq, Hash, Clone, Copy)]
enum Last<'a> {
    Str(&'a str),
    Num(u32),
}

#[derive(PartialEq, Eq, Hash, Clone, Copy)]
enum LevelNode {
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

pub struct Records<'a> {
    out: Vec<ExportJsonObject<'a>>,
    /// Numbers from 1: 0 is the anonymous name.
    names: HashMap<(u32, Last<'a>), u32>,
    /// Numbers from 1: 0 is level zero.
    levels: HashMap<LevelNode, u32>,
    exprs: HashMap<ExprNode<'a>, u32>,
    hints: std::slice::Iter<'a, Hint>,
}

fn text(s: &[u8]) -> Result<&str, String> {
    std::str::from_utf8(s).map_err(|_| "text is not UTF-8".into())
}

fn small<T: TryFrom<u64>>(n: u64) -> Result<T, String> {
    T::try_from(n).map_err(|_| format!("{n} is too large for nanoda"))
}

/// CE has no names of bound variables and no binder kinds, and nanoda's checks read neither:
/// every bound variable gets the anonymous name (number 0) and the default kind.
const BINDER: (u32, BinderStyle) = (0, BinderStyle::Default);

impl<'a> Records<'a> {
    pub fn new(hints: &'a [Hint]) -> Self {
        Records {
            out: Vec::new(),
            names: HashMap::new(),
            levels: HashMap::new(),
            exprs: HashMap::new(),
            hints: hints.iter(),
        }
    }

    pub fn finish(mut self) -> Result<Vec<ExportJsonObject<'a>>, String> {
        match self.hints.next() {
            None => Ok(self.out),
            Some(_) => Err("a hint too many".into()),
        }
    }

    fn push(&mut self, val: V<'a>, i: Option<BackRef>) {
        self.out.push(ExportJsonObject { val, i });
    }

    fn name(&mut self, n: &'a Name) -> Result<u32, String> {
        let (pre, last) = match n {
            Name::Anonymous => return Ok(0),
            Name::Str(p, s) => (self.name(p)?, Last::Str(text(s)?)),
            Name::Num(p, i) => (self.name(p)?, Last::Num(small(*i)?)),
        };
        if let Some(i) = self.names.get(&(pre, last)) {
            return Ok(*i);
        }
        let i = small(self.names.len() as u64 + 1)?;
        self.names.insert((pre, last), i);
        let val = match last {
            Last::Str(s) => V::NameStr { pre, str: Cow::Borrowed(s) },
            Last::Num(i) => V::NameNum { pre, i },
        };
        self.push(val, Some(BackRef::In(i)));
        Ok(i)
    }

    fn names(&mut self, l: &'a [Name]) -> Result<Vec<u32>, String> {
        l.iter().map(|n| self.name(n)).collect()
    }

    fn level(&mut self, l: &'a Level) -> Result<u32, String> {
        let node = match l {
            Level::Zero => return Ok(0),
            Level::Succ(a) => LevelNode::Succ(self.level(a)?),
            Level::Max(a, b) => LevelNode::Max(self.level(a)?, self.level(b)?),
            Level::IMax(a, b) => LevelNode::IMax(self.level(a)?, self.level(b)?),
            Level::Param(n) => LevelNode::Param(self.name(n)?),
        };
        self.level_node(node)
    }

    fn level_node(&mut self, node: LevelNode) -> Result<u32, String> {
        if let Some(i) = self.levels.get(&node) {
            return Ok(*i);
        }
        let i = small(self.levels.len() as u64 + 1)?;
        self.levels.insert(node, i);
        let val = match node {
            LevelNode::Succ(a) => V::LevelSucc(a),
            LevelNode::Max(a, b) => V::LevelMax([a, b]),
            LevelNode::IMax(a, b) => V::LevelIMax([a, b]),
            LevelNode::Param(n) => V::LevelParam(n),
        };
        self.push(val, Some(BackRef::Il(i)));
        Ok(i)
    }

    /// Universe parameters: nanoda wants each to be a level already.
    fn lparams(&mut self, l: &'a [Name]) -> Result<Vec<u32>, String> {
        let names = self.names(l)?;
        for n in &names {
            self.level_node(LevelNode::Param(*n))?;
        }
        Ok(names)
    }

    /// The number of the term with table `e`: that of its last node. (That `e` is the only
    /// table of its term is `run`'s to check, not needed here.)
    fn expr(&mut self, e: &'a Expr) -> Result<u32, String> {
        // The numbers of the nodes so far.
        let mut done = Vec::with_capacity(e.nodes.len());
        for n in &e.nodes {
            done.push(self.node(n, &done)?);
        }
        done.pop().ok_or("a term without nodes".into())
    }

    fn node(&mut self, n: &'a Node, done: &[u32]) -> Result<u32, String> {
        let child = |c: &u32| done.get(*c as usize).copied().ok_or("a child that is not an earlier node");
        let node = match n {
            Node::BVar(i) => ExprNode::BVar(small(*i)?),
            Node::Sort(l) => ExprNode::Sort(self.level(l)?),
            Node::Const(n, us) => {
                let n = self.name(n)?;
                ExprNode::Const(n, us.iter().map(|u| self.level(u)).collect::<Result<_, _>>()?)
            }
            Node::App(f, a) => ExprNode::App(child(f)?, child(a)?),
            Node::Lam(t, b) => ExprNode::Lam(child(t)?, child(b)?),
            Node::Forall(t, b) => ExprNode::Pi(child(t)?, child(b)?),
            Node::Let(t, v, b, have) => ExprNode::Let(child(t)?, child(v)?, child(b)?, *have),
            Node::Lit(Literal::Nat(digits)) => {
                if digits.last() == Some(&0) {
                    return Err("a number with a zero as its last digit".into());
                }
                ExprNode::Nat(digits)
            }
            Node::Lit(Literal::Str(s)) => ExprNode::Str(text(s)?),
            Node::Proj(s, i, x) => ExprNode::Proj(self.name(s)?, small(*i)?, child(x)?),
        };
        if let Some(i) = self.exprs.get(&node) {
            return Ok(*i);
        }
        let i = small(self.exprs.len() as u64)?;
        let (binder_name, binder_info) = BINDER;
        let val = match node.clone() {
            ExprNode::BVar(i) => V::ExprBVar(i),
            ExprNode::Sort(l) => V::ExprSort(l),
            ExprNode::Const(name, levels) => V::ExprConst { name, levels },
            ExprNode::App(fun, arg) => V::ExprApp { fun, arg },
            ExprNode::Lam(binder_type, body) => V::ExprLambda { binder_name, binder_type, body, binder_info },
            ExprNode::Pi(binder_type, body) => V::ExprPi { binder_name, binder_type, body, binder_info },
            ExprNode::Let(ty, value, body, nondep) => V::ExprLet { name: binder_name, ty, value, body, nondep },
            ExprNode::Nat(digits) => V::NatLit(BigUint::from_bytes_le(digits)),
            ExprNode::Str(s) => V::StrLit(Cow::Borrowed(s)),
            ExprNode::Proj(type_name, idx, structure) => V::ExprProj { type_name, idx, structure },
        };
        self.exprs.insert(node, i);
        self.push(val, Some(BackRef::Ie(i)));
        Ok(i)
    }

    /// Name, universe parameters, type.
    fn constant(&mut self, c: &'a ConstVal) -> Result<(u32, Vec<u32>, u32), String> {
        Ok((self.name(&c.name)?, self.lparams(&c.lparams)?, self.expr(&c.ty)?))
    }

    /// Declaration `d`, which defines `names`: nanoda gets exactly these, in this order.
    pub fn decl(&mut self, d: &'a Decl, names: &'a [Name]) -> Result<(), String> {
        if !ce::is_safe(d) {
            return Err("an unsafe declaration".into());
        }
        let val = match d {
            // K2: a statement form is an axiom to the kernel.
            Decl::Axiom(c, _) | Decl::Stmt(_, c) => {
                let (name, uparams, ty) = self.constant(c)?;
                V::Axiom { name, uparams, ty, is_unsafe: false }
            }
            Decl::Defn(c, v, h, _, _) => {
                let (name, uparams, ty) = self.constant(c)?;
                let hint = match h {
                    Hints::Opaque => ReducibilityHint::Opaque,
                    Hints::Abbrev => ReducibilityHint::Abbrev,
                    // nanoda reads a height of 16 bits.
                    Hints::Regular(n) => ReducibilityHint::Regular(small::<u16>(u64::from(*n))?.into()),
                };
                V::Defn { name, uparams, ty, value: self.expr(v)?, hint, safety: DefinitionSafety::Safe }
            }
            Decl::Thm(c, v, _) => {
                let (name, uparams, ty) = self.constant(c)?;
                V::Thm { name, uparams, ty, value: self.expr(v)? }
            }
            Decl::Opaque(c, v, _, _) => {
                let (name, uparams, ty) = self.constant(c)?;
                V::Opaque { name, uparams, ty, value: self.expr(v)?, is_unsafe: false }
            }
            Decl::Quot => return self.quot(names),
            Decl::Induct(lparams, params, types, _) => return self.block(lparams, *params, types, names),
        };
        if names.len() != 1 || !name_eq(&names[0], &ce_name(d)?.name) {
            return Err("a constant with other names".into());
        }
        self.push(val, None);
        Ok(())
    }

    fn quot(&mut self, names: &'a [Name]) -> Result<(), String> {
        let Some(Hint::Quot(types)) = self.hints.next() else {
            return Err("no hint for Quot".into());
        };
        let kinds = [QuotKind::Ty, QuotKind::Ctor, QuotKind::Lift, QuotKind::Ind];
        if names.len() != 4 || types.len() != 4 {
            return Err("Quot is four constants".into());
        }
        for ((n, (lparams, ty)), kind) in names.iter().zip(types).zip(kinds) {
            let val = V::Quot { name: self.name(n)?, uparams: self.lparams(lparams)?, ty: self.expr(ty)?, kind };
            self.push(val, None);
        }
        Ok(())
    }

    fn block(
        &mut self,
        lparams: &'a [Name],
        params: u64,
        types: &'a [IndType],
        names: &'a [Name],
    ) -> Result<(), String> {
        let Some(Hint::Block(hint)) = self.hints.next() else {
            return Err("no hint for a block".into());
        };
        let defined = types.iter().map(|t| &t.name);
        let defined = defined.chain(types.iter().flat_map(|t| t.ctors.iter().map(|c| &c.name)));
        let defined: Vec<&Name> = defined.chain(hint.recs.iter().map(|r| &r.name)).collect();
        if defined.len() != names.len() || !defined.iter().zip(names).all(|(a, b)| name_eq(a, b)) {
            return Err("a block with other names".into());
        }
        let ctors: usize = types.iter().map(|t| t.ctors.len()).sum();
        if hint.types.len() != types.len() || hint.fields.len() != ctors {
            return Err("a hint for another block".into());
        }
        let num_params = small(params)?;
        let uparams = self.lparams(lparams)?;
        let all = types.iter().map(|t| self.name(&t.name)).collect::<Result<Vec<_>, _>>()?;
        let (mut ind_vals, mut ctor_vals, mut rec_vals) = (Vec::new(), Vec::new(), Vec::new());
        let mut fields = hint.fields.iter();
        for ((t, h), induct) in types.iter().zip(&hint.types).zip(&all) {
            let ty = self.expr(&t.ty)?;
            let mut own = Vec::new();
            for (k, (c, f)) in t.ctors.iter().zip(&mut fields).enumerate() {
                let name = self.name(&c.name)?;
                own.push(name);
                ctor_vals.push(Constructor {
                    name,
                    uparams: uparams.clone(),
                    ty: self.expr(&c.ty)?,
                    is_unsafe: false,
                    cidx: small(k as u64)?,
                    num_params,
                    num_fields: *f,
                    induct: *induct,
                });
            }
            ind_vals.push(IndInfo {
                name: *induct,
                uparams: uparams.clone(),
                ty,
                all: all.clone(),
                ctors: own,
                is_rec: h.is_rec,
                is_reflexive: false, // nanoda does not read it
                num_indices: h.indices,
                num_nested: h.nested,
                num_params,
                is_unsafe: false,
            });
        }
        for r in &hint.recs {
            let mut rules = Vec::new();
            for x in &r.rules {
                rules.push(RecursorRule { ctor: self.name(&x.ctor)?, nfields: x.fields, rhs: self.expr(&x.rhs)? });
            }
            rec_vals.push(Recursor {
                name: self.name(&r.name)?,
                uparams: self.lparams(&r.lparams)?,
                ty: self.expr(&r.ty)?,
                is_unsafe: false,
                num_params: r.params,
                num_indices: r.indices,
                num_motives: r.motives,
                num_minors: r.minors,
                rules,
                all: all.clone(),
                k: r.k,
            });
        }
        self.push(V::Inductive { ind_vals, ctor_vals, rec_vals }, None);
        Ok(())
    }
}

/// The constant that `d` is, if it is only one.
fn ce_name(d: &Decl) -> Result<&ConstVal, String> {
    match d {
        Decl::Axiom(c, _)
        | Decl::Stmt(_, c)
        | Decl::Defn(c, ..)
        | Decl::Thm(c, ..)
        | Decl::Opaque(c, ..) => Ok(c),
        Decl::Quot | Decl::Induct(..) => Err("more than one constant".into()),
    }
}
