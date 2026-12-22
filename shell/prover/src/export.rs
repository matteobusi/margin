//! Reads a lean4export file (format 3.1) as declarations in CE, with the hints for nanoda.
use margin_core::ce::*;
use margin_nanoda::{BlockHint, Hint, RecHint, RuleHint, TypeHint};
use num_bigint::BigUint;
use serde::Deserialize;
use serde_json::Value;
use std::io::BufRead;

/// A declaration, the names that it defines, and its hint (a block's or `Quot`'s).
#[derive(Clone)]
pub struct Exported {
    pub decl: Decl,
    pub names: Vec<Name>,
    pub hint: Option<Hint>,
}

type Error = String;

#[derive(Default)]
struct Reader {
    names: Vec<Name>,
    levels: Vec<Level>,
    /// Trees are built for each declaration: a table of trees would copy shared parts often.
    exprs: Vec<Value>,
}

fn field<T: for<'a> Deserialize<'a>>(v: &Value, k: &str) -> Result<T, Error> {
    let x = v.get(k).ok_or_else(|| format!("no field {k}: {v}"))?;
    T::deserialize(x).map_err(|e| format!("{k}: {e}"))
}

fn binder_info(v: &Value) -> Result<BinderInfo, Error> {
    Ok(match field::<String>(v, "binderInfo")?.as_str() {
        "default" => BinderInfo::Default,
        "implicit" => BinderInfo::Implicit,
        "strictImplicit" => BinderInfo::StrictImplicit,
        "instImplicit" => BinderInfo::InstImplicit,
        x => return Err(format!("binder {x}")),
    })
}

impl Reader {
    fn name(&self, i: usize) -> Result<Name, Error> {
        self.names.get(i).cloned().ok_or_else(|| format!("no name {i}"))
    }
    fn names(&self, v: &Value, k: &str) -> Result<Vec<Name>, Error> {
        field::<Vec<usize>>(v, k)?.into_iter().map(|i| self.name(i)).collect()
    }
    fn level(&self, i: usize) -> Result<Level, Error> {
        self.levels.get(i).cloned().ok_or_else(|| format!("no level {i}"))
    }
    fn field_name(&self, v: &Value, k: &str) -> Result<Name, Error> {
        self.name(field(v, k)?)
    }
    fn field_expr(&self, v: &Value, k: &str) -> Result<Expr, Error> {
        self.expr(field(v, k)?)
    }
    fn sub(&self, v: &Value, k: &str) -> Result<Box<Expr>, Error> {
        self.field_expr(v, k).map(Box::new)
    }

    fn expr(&self, i: usize) -> Result<Expr, Error> {
        let v = self.exprs.get(i).ok_or_else(|| format!("no expression {i}"))?;
        let (kind, x) = v
            .as_object()
            .and_then(|o| o.iter().find(|(k, _)| *k != "ie"))
            .ok_or_else(|| format!("expression {v}"))?;
        Ok(match kind.as_str() {
            "bvar" => Expr::BVar(field(v, kind)?),
            "sort" => Expr::Sort(self.level(field(v, kind)?)?),
            "const" => {
                let us = field::<Vec<usize>>(x, "us")?;
                let us = us.into_iter().map(|u| self.level(u)).collect::<Result<_, _>>()?;
                Expr::Const(self.field_name(x, "name")?, us)
            }
            "app" => Expr::App(self.sub(x, "fn")?, self.sub(x, "arg")?),
            "lam" | "forallE" => {
                let n = self.field_name(x, "name")?;
                let (t, b, i) = (self.sub(x, "type")?, self.sub(x, "body")?, binder_info(x)?);
                if kind == "lam" { Expr::Lam(n, t, b, i) } else { Expr::Forall(n, t, b, i) }
            }
            "letE" => {
                let n = self.field_name(x, "name")?;
                let (t, v, b) = (self.sub(x, "type")?, self.sub(x, "value")?, self.sub(x, "body")?);
                Expr::Let(n, t, v, b, field(x, "nondep")?)
            }
            "natVal" => {
                let n: BigUint = field::<String>(v, kind)?.parse().map_err(|_| "natVal")?;
                Expr::Lit(Literal::Nat(if n == BigUint::ZERO { vec![] } else { n.to_bytes_le() }))
            }
            "strVal" => Expr::Lit(Literal::Str(field::<String>(v, kind)?.into_bytes())),
            "proj" => Expr::Proj(self.field_name(x, "typeName")?, field(x, "idx")?, self.sub(x, "struct")?),
            _ => return Err(format!("expression {kind}")),
        })
    }

    fn constant(&self, v: &Value) -> Result<ConstVal, Error> {
        Ok(ConstVal {
            name: self.field_name(v, "name")?,
            lparams: self.names(v, "levelParams")?,
            ty: self.field_expr(v, "type")?,
        })
    }

    fn block(&self, v: &Value) -> Result<Exported, Error> {
        let (types, ctors, recs): (Vec<Value>, Vec<Value>, Vec<Value>) =
            (field(v, "types")?, field(v, "ctors")?, field(v, "recs")?);
        let first = types.first().ok_or("an empty block")?;
        let mut hint = BlockHint { types: vec![], fields: vec![], recs: vec![] };
        let mut out = Vec::new();
        for t in &types {
            hint.types.push(TypeHint {
                indices: field(t, "numIndices")?,
                is_rec: field(t, "isRec")?,
                nested: field(t, "numNested")?,
            });
            let mut own = Vec::new();
            for c in field::<Vec<usize>>(t, "ctors")? {
                let c = ctors.iter().find(|x| x["name"] == c).ok_or("no constructor")?;
                hint.fields.push(field(c, "numFields")?);
                own.push(Ctor { name: self.field_name(c, "name")?, ty: self.field_expr(c, "type")? });
            }
            out.push(IndType { name: self.field_name(t, "name")?, ty: self.field_expr(t, "type")?, ctors: own });
        }
        for r in &recs {
            let mut rules = Vec::new();
            for x in field::<Vec<Value>>(r, "rules")? {
                rules.push(RuleHint {
                    ctor: self.field_name(&x, "ctor")?,
                    fields: field(&x, "nfields")?,
                    rhs: self.field_expr(&x, "rhs")?,
                });
            }
            hint.recs.push(RecHint {
                name: self.field_name(r, "name")?,
                lparams: self.names(r, "levelParams")?,
                ty: self.field_expr(r, "type")?,
                params: field(r, "numParams")?,
                indices: field(r, "numIndices")?,
                motives: field(r, "numMotives")?,
                minors: field(r, "numMinors")?,
                rules,
                k: field(r, "k")?,
            });
        }
        let names = out.iter().map(|t| t.name.clone());
        let names = names.chain(out.iter().flat_map(|t| t.ctors.iter().map(|c| c.name.clone())));
        // `names(d)`: `T.rec` for each type, in order; then those of a nested block.
        let rec = |t: &IndType| Name::Str(Box::new(t.name.clone()), b"rec".to_vec());
        hint.recs.sort_by_key(|r| out.iter().position(|t| name_eq(&r.name, &rec(t))).unwrap_or(usize::MAX));
        let names = names.chain(hint.recs.iter().map(|r| r.name.clone())).collect();
        let decl =
            Decl::Induct(self.names(first, "levelParams")?, field(first, "numParams")?, out, field(first, "isUnsafe")?);
        Ok(Exported { decl, names, hint: Some(Hint::Block(hint)) })
    }
}

/// The declarations of an export, in its order.
pub fn read(input: impl BufRead) -> Result<Vec<Exported>, Error> {
    let mut r = Reader { names: vec![Name::Anonymous], levels: vec![Level::Zero], exprs: vec![] };
    let mut out = Vec::new();
    let mut quot = Vec::new();
    for line in input.lines() {
        let line = line.map_err(|e| e.to_string())?;
        if line.trim().is_empty() {
            continue;
        }
        let v: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
        if v.get("ie").is_some() {
            r.exprs.push(v);
            continue;
        }
        let (kind, x) = v
            .as_object()
            .and_then(|o| o.iter().find(|(k, _)| *k != "in" && *k != "il"))
            .ok_or_else(|| format!("line {line}"))?;
        let pair = |r: &Reader| -> Result<(Box<Level>, Box<Level>), Error> {
            let [a, b] = field::<[usize; 2]>(&v, kind)?;
            Ok((Box::new(r.level(a)?), Box::new(r.level(b)?)))
        };
        let decl = match kind.as_str() {
            "meta" => continue,
            "str" => {
                let n = Name::Str(Box::new(r.field_name(x, "pre")?), field::<String>(x, "str")?.into_bytes());
                r.names.push(n);
                continue;
            }
            "num" => {
                let n = Name::Num(Box::new(r.field_name(x, "pre")?), field(x, "i")?);
                r.names.push(n);
                continue;
            }
            "succ" => {
                let l = Level::Succ(Box::new(r.level(field(&v, kind)?)?));
                r.levels.push(l);
                continue;
            }
            "max" => {
                let (a, b) = pair(&r)?;
                r.levels.push(Level::Max(a, b));
                continue;
            }
            "imax" => {
                let (a, b) = pair(&r)?;
                r.levels.push(Level::IMax(a, b));
                continue;
            }
            "param" => {
                let l = Level::Param(r.name(field(&v, kind)?)?);
                r.levels.push(l);
                continue;
            }
            "axiom" => Decl::Axiom(r.constant(x)?, field(x, "isUnsafe")?),
            "thm" => Decl::Thm(r.constant(x)?, r.field_expr(x, "value")?, r.names(x, "all")?),
            "opaque" => {
                Decl::Opaque(r.constant(x)?, r.field_expr(x, "value")?, field(x, "isUnsafe")?, r.names(x, "all")?)
            }
            "def" => {
                let hints = match &x["hints"] {
                    Value::String(s) if s == "opaque" => Hints::Opaque,
                    Value::String(s) if s == "abbrev" => Hints::Abbrev,
                    h => Hints::Regular(field(h, "regular")?),
                };
                let safety = match field::<String>(x, "safety")?.as_str() {
                    "safe" => Safety::Safe,
                    "unsafe" => Safety::Unsafe,
                    "partial" => Safety::Partial,
                    s => return Err(format!("safety {s}")),
                };
                Decl::Defn(r.constant(x)?, r.field_expr(x, "value")?, hints, safety, r.names(x, "all")?)
            }
            "quot" => {
                let c = r.constant(x)?;
                quot.push((c.lparams, c.ty));
                if quot.len() == 4 {
                    let hint = Some(Hint::Quot(std::mem::take(&mut quot)));
                    out.push(Exported { decl: Decl::Quot, names: names(&Decl::Quot), hint });
                }
                continue;
            }
            "inductive" => {
                out.push(r.block(x)?);
                continue;
            }
            _ => return Err(format!("line {kind}")),
        };
        out.push(Exported { names: names(&decl), decl, hint: None });
    }
    Ok(out)
}
