//! Reads a lean4export file (format 3.1) as declarations in CE, with the hints for nanoda.
use crate::table::Pool;
use margin_core::ce::*;
use margin_nanoda::{BlockHint, Hint, RecHint, RuleHint, TypeHint};
use num_bigint::BigUint;
use serde::Deserialize;
use serde_json::Value;
use std::io::BufRead;
use std::path::Path;
use std::process::Command;

/// A declaration, the names that it defines, and its hint (a block's or `Quot`'s).
#[derive(Clone)]
pub struct Exported {
    pub decl: Decl,
    pub names: Vec<Name>,
    pub hint: Option<Hint>,
}

type Error = String;

/// Run the `leanexport` next to `lean`, with `args`, and write what it gives to `out`. `lean_path`:
/// where modules are, other than Lean's own.
pub fn lean_export(lean: &Path, lean_path: Option<&str>, args: &[&str], out: &Path) -> Result<(), Error> {
    let bin = lean.parent().ok_or("not the path of `lean`")?;
    let err = |e: std::io::Error| format!("{}: {e}", out.display());
    // The exporter asks the `lean` of `PATH` where the library is.
    let old = std::env::var_os("PATH").unwrap_or_default();
    let path = std::env::join_paths([bin.to_path_buf()].into_iter().chain(std::env::split_paths(&old)));
    let mut c = Command::new(bin.join("leanexport"));
    c.env("PATH", path.map_err(|e| e.to_string())?).env_remove("LEAN_PATH").env_remove("LEAN_SYSROOT");
    c.env("LEAN_BACKTRACE", "0");
    if let Some(p) = lean_path {
        c.env("LEAN_PATH", p);
    }
    let s = c.args(args).stdout(std::fs::File::create(out).map_err(err)?).status();
    match s.map_err(|e| format!("leanexport: {e}"))?.success() {
        true => Ok(()),
        false => Err(format!("leanexport {}: it failed", args.join(" "))),
    }
}

/// The parts of the declarations of an export that is read.
pub struct Reader {
    names: Vec<Name>,
    levels: Vec<Level>,
    pool: Pool,
    /// The place in `pool` of each expression of the export.
    exprs: Vec<u32>,
    /// What the export says of the exporter and of Lean.
    pub meta: Value,
}

fn field<T: for<'a> Deserialize<'a>>(v: &Value, k: &str) -> Result<T, Error> {
    let x = v.get(k).ok_or_else(|| format!("no field {k}: {v}"))?;
    T::deserialize(x).map_err(|e| format!("{k}: {e}"))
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

    /// Read expression line `v`.
    fn add_expr(&mut self, v: &Value) -> Result<(), Error> {
        let (kind, x) = v
            .as_object()
            .and_then(|o| o.iter().find(|(k, _)| *k != "ie"))
            .ok_or_else(|| format!("expression {v}"))?;
        let sub = |k: &str| -> Result<u32, Error> {
            let i: usize = field(x, k)?;
            self.exprs.get(i).copied().ok_or_else(|| format!("no expression {i}"))
        };
        let node = match kind.as_str() {
            "bvar" => Node::BVar(field(v, kind)?),
            "sort" => Node::Sort(self.level(field(v, kind)?)?),
            "const" => {
                let us = field::<Vec<usize>>(x, "us")?;
                let us = us.into_iter().map(|u| self.level(u)).collect::<Result<_, _>>()?;
                Node::Const(self.field_name(x, "name")?, us)
            }
            "app" => Node::App(sub("fn")?, sub("arg")?),
            "lam" => Node::Lam(sub("type")?, sub("body")?),
            "forallE" => Node::Forall(sub("type")?, sub("body")?),
            "letE" => Node::Let(sub("type")?, sub("value")?, sub("body")?, field(x, "nondep")?),
            "natVal" => {
                let n: BigUint = field::<String>(v, kind)?.parse().map_err(|_| "natVal")?;
                Node::Lit(Literal::Nat(if n == BigUint::ZERO { vec![] } else { n.to_bytes_le() }))
            }
            "strVal" => Node::Lit(Literal::Str(field::<String>(v, kind)?.into_bytes())),
            "proj" => Node::Proj(self.field_name(x, "typeName")?, field(x, "idx")?, sub("struct")?),
            _ => return Err(format!("expression {kind}")),
        };
        let at = self.pool.add(node);
        self.exprs.push(at);
        Ok(())
    }

    fn expr(&self, i: usize) -> Result<Expr, Error> {
        self.exprs.get(i).map(|at| self.pool.table(*at)).ok_or_else(|| format!("no expression {i}"))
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
        // `names(d)`: `T.rec` for each type, in order; then `T.rec_1`, … of the first type, for a
        // nested block. (The export has them in another order.)
        let rec = |t: &IndType, s: String| Name::Str(Box::new(t.name.clone()), s.into_bytes());
        let rec = |i: usize| match out.get(i) {
            Some(t) => rec(t, "rec".into()),
            None => rec(&out[0], format!("rec_{}", i - out.len() + 1)),
        };
        let mut recs = Vec::new();
        for i in 0..hint.recs.len() {
            let at = hint.recs.iter().position(|r| name_eq(&r.name, &rec(i)));
            recs.push(hint.recs.swap_remove(at.ok_or("other recursors than those of the block")?));
        }
        hint.recs = recs;
        let names = names.chain(hint.recs.iter().map(|r| r.name.clone())).collect();
        let decl =
            Decl::Induct(self.names(first, "levelParams")?, field(first, "numParams")?, out, field(first, "isUnsafe")?);
        Ok(Exported { decl, names, hint: Some(Hint::Block(hint)) })
    }
}

/// The declarations of an export, in its order.
pub fn read(input: impl BufRead) -> Result<Vec<Exported>, Error> {
    let mut r = Reader::default();
    let mut out = Vec::new();
    r.each(input, |r, lines| Ok(out.push(r.declaration(lines)?)))?;
    Ok(out)
}

fn kind(v: &Value) -> Result<(&str, &Value), Error> {
    let part = |k: &str| k == "in" || k == "il" || k == "ie";
    let x = v.as_object().and_then(|o| o.iter().find(|(k, _)| !part(k)));
    x.map(|(k, x)| (k.as_str(), x)).ok_or_else(|| format!("line {v}"))
}

impl Default for Reader {
    fn default() -> Reader {
        let (names, levels) = (vec![Name::Anonymous], vec![Level::Zero]);
        Reader { names, levels, pool: Pool::default(), exprs: vec![], meta: Value::Null }
    }
}

impl Reader {
    /// Read an export, and call `f` for each declaration, with its line. (`Quot` has four.) The
    /// reader keeps the parts of all of them, so it can give each declaration again.
    pub fn each(&mut self, input: impl BufRead, mut f: impl FnMut(&Reader, &str) -> Result<(), Error>) -> Result<(), Error> {
        let mut quot = Vec::new();
        for line in input.lines() {
            let line = line.map_err(|e| e.to_string())?;
            if line.trim().is_empty() || self.part(&line)? {
                continue;
            }
            if line.starts_with("{\"quot\"") {
                quot.push(line);
                if quot.len() == 4 {
                    f(self, &std::mem::take(&mut quot).join("\n"))?;
                }
                continue;
            }
            f(self, &line)?;
        }
        if quot.is_empty() { Ok(()) } else { Err("a part of `Quot`".into()) }
    }

    /// Read a line that gives a name, a level, an expression, or what the export says of itself.
    /// Whether it is one.
    fn part(&mut self, line: &str) -> Result<bool, Error> {
        // The lines of declarations are read by `declaration`.
        if ["{\"axiom\"", "{\"def\"", "{\"inductive\"", "{\"opaque\"", "{\"quot\"", "{\"thm\""].iter().any(|k| line.starts_with(k)) {
            return Ok(false);
        }
        let v: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
        // Each line has the number that a reader who counts gives it.
        for (k, next) in [("in", self.names.len()), ("il", self.levels.len()), ("ie", self.exprs.len())] {
            if v.get(k).is_some_and(|i| *i != next) {
                return Err(format!("not number {next}: {line}"));
            }
        }
        if v.get("ie").is_some() {
            self.add_expr(&v)?;
            return Ok(true);
        }
        let (kind, x) = kind(&v)?;
        let pair = || -> Result<(Box<Level>, Box<Level>), Error> {
            let [a, b] = field::<[usize; 2]>(&v, kind)?;
            Ok((Box::new(self.level(a)?), Box::new(self.level(b)?)))
        };
        let level = match kind {
            "meta" => {
                self.meta = x.clone();
                return Ok(true);
            }
            "str" => {
                let n = Name::Str(Box::new(self.field_name(x, "pre")?), field::<String>(x, "str")?.into_bytes());
                self.names.push(n);
                return Ok(true);
            }
            "num" => {
                let n = Name::Num(Box::new(self.field_name(x, "pre")?), field(x, "i")?);
                self.names.push(n);
                return Ok(true);
            }
            "succ" => Level::Succ(Box::new(self.level(field(&v, kind)?)?)),
            "max" => pair().map(|(a, b)| Level::Max(a, b))?,
            "imax" => pair().map(|(a, b)| Level::IMax(a, b))?,
            "param" => Level::Param(self.name(field(&v, kind)?)?),
            _ => return Err(format!("line {kind}")),
        };
        self.levels.push(level);
        Ok(true)
    }

    /// The declaration of `lines`, which `each` gave.
    pub fn declaration(&self, lines: &str) -> Result<Exported, Error> {
        let values = lines.lines().map(serde_json::from_str).collect::<Result<Vec<Value>, _>>().map_err(|e| e.to_string())?;
        let (kind, x) = kind(values.first().ok_or("no line")?)?;
        let decl = match kind {
            "axiom" => Decl::Axiom(self.constant(x)?, field(x, "isUnsafe")?),
            "thm" => Decl::Thm(self.constant(x)?, self.field_expr(x, "value")?),
            "opaque" => Decl::Opaque(self.constant(x)?, self.field_expr(x, "value")?, field(x, "isUnsafe")?),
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
                Decl::Defn(self.constant(x)?, self.field_expr(x, "value")?, hints, safety)
            }
            "quot" => {
                let parts = values.iter().map(|v| self.constant(&v["quot"]).map(|c| (c.lparams, c.ty)));
                let hint = Some(Hint::Quot(parts.collect::<Result<_, _>>()?));
                return Ok(Exported { decl: Decl::Quot, names: names(&Decl::Quot), hint });
            }
            "inductive" => return self.block(x),
            _ => return Err(format!("line {kind}")),
        };
        Ok(Exported { names: names(&decl), decl, hint: None })
    }
}
