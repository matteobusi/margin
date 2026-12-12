//! Margin's export records → nanoda's export records, without JSON.
//!
//! Each record here must equal what nanoda's `serde_json::from_str` makes of the line that
//! [`margin_canon::lean4export::write_ndjson`] writes for the same record. Then
//! `parse_export_records` (third_party/nanoda-patches/0001) treats it exactly as it would
//! treat that line. `tests/records.rs` checks this equality record by record.
//!
//! Range checks follow the JSON route. A number that does not fit nanoda's field type
//! fails serde there and is an error here. A reducibility height above `u16` fails the
//! JSON writer there and is an error here.

use margin_canon::lean4export::{ExprRec, Record};
use margin_canon::{BinderInfo, Hints, QuotKind, Safety};
use nanoda_lib::env::ReducibilityHint;
use nanoda_lib::expr::BinderStyle;
use nanoda_lib::parser::{
    BackRef, Constructor, DefinitionSafety, ExportJsonObject, ExportJsonVal as V, IndInfo, QuotKind as NQuot, Recursor,
    RecursorRule,
};
use num_bigint::BigUint;
use std::borrow::Cow;

fn small<T: TryFrom<u64>>(v: u64, what: &str) -> Result<T, String> {
    T::try_from(v).map_err(|_| format!("{what} {v} out of range"))
}

fn binder(bi: BinderInfo) -> BinderStyle {
    match bi {
        BinderInfo::Default => BinderStyle::Default,
        BinderInfo::Implicit => BinderStyle::Implicit,
        BinderInfo::StrictImplicit => BinderStyle::StrictImplicit,
        BinderInfo::InstImplicit => BinderStyle::InstanceImplicit,
    }
}

pub fn convert<'a>(r: Record<'a>) -> Result<ExportJsonObject<'a>, String> {
    let (val, i) = match r {
        Record::NameStr { idx, pre, s } => (V::NameStr { pre, str: Cow::Borrowed(s) }, Some(BackRef::In(idx))),
        Record::NameNum { idx, pre, i } => (V::NameNum { pre, i }, Some(BackRef::In(idx))),
        Record::Succ { idx, l } => (V::LevelSucc(l), Some(BackRef::Il(idx))),
        Record::Max { idx, a, b } => (V::LevelMax([a, b]), Some(BackRef::Il(idx))),
        Record::IMax { idx, a, b } => (V::LevelIMax([a, b]), Some(BackRef::Il(idx))),
        Record::Param { idx, name } => (V::LevelParam(name), Some(BackRef::Il(idx))),
        Record::Expr { idx, e } => {
            let v = match e {
                ExprRec::BVar(i) => V::ExprBVar(i),
                ExprRec::Sort(l) => V::ExprSort(l),
                ExprRec::Const { name, us } => V::ExprConst { name, levels: us },
                ExprRec::App { f, a } => V::ExprApp { fun: f, arg: a },
                ExprRec::Lam { name, ty, body, bi } => {
                    V::ExprLambda { binder_name: name, binder_type: ty, body, binder_info: binder(bi) }
                }
                ExprRec::Pi { name, ty, body, bi } => {
                    V::ExprPi { binder_name: name, binder_type: ty, body, binder_info: binder(bi) }
                }
                ExprRec::Let { name, ty, val, body, nondep } => V::ExprLet { name, ty, value: val, body, nondep },
                ExprRec::NatLit(be) => V::NatLit(BigUint::from_bytes_be(be)),
                ExprRec::StrLit(s) => V::StrLit(Cow::Borrowed(s)),
                ExprRec::Proj { type_name, idx, structure } => {
                    V::ExprProj { type_name, idx: small(idx, "projection index")?, structure }
                }
            };
            (v, Some(BackRef::Ie(idx)))
        }
        Record::Axiom { name, lparams, ty, is_unsafe } => (V::Axiom { name, uparams: lparams, ty, is_unsafe }, None),
        Record::Thm { name, lparams, ty, val } => (V::Thm { name, uparams: lparams, ty, value: val }, None),
        Record::Def { name, lparams, ty, val, hints, safety } => {
            let hint = match hints {
                Hints::Opaque => ReducibilityHint::Opaque,
                Hints::Abbrev => ReducibilityHint::Abbrev,
                Hints::Regular(h) => ReducibilityHint::Regular(u32::from(small::<u16>(u64::from(h), "reducibility height")?)),
            };
            let safety = match safety {
                Safety::Safe => DefinitionSafety::Safe,
                Safety::Unsafe => DefinitionSafety::Unsafe,
                Safety::Partial => DefinitionSafety::Partial,
            };
            (V::Defn { name, uparams: lparams, ty, value: val, hint, safety }, None)
        }
        Record::Opaque { name, lparams, ty, val, is_unsafe } => {
            (V::Opaque { name, uparams: lparams, ty, value: val, is_unsafe }, None)
        }
        Record::Quot { name, lparams, ty, kind } => {
            let kind = match kind {
                QuotKind::Type => NQuot::Ty,
                QuotKind::Ctor => NQuot::Ctor,
                QuotKind::Lift => NQuot::Lift,
                QuotKind::Ind => NQuot::Ind,
            };
            (V::Quot { name, uparams: lparams, ty, kind }, None)
        }
        Record::Inductive { types, ctors, recs } => {
            let ind_vals = types
                .into_iter()
                .map(|t| {
                    Ok(IndInfo {
                        name: t.name,
                        uparams: t.lparams,
                        ty: t.ty,
                        all: t.all,
                        ctors: t.ctors,
                        is_rec: t.is_rec,
                        is_reflexive: t.is_reflexive,
                        num_indices: small(t.num_indices, "numIndices")?,
                        num_nested: small(t.num_nested, "numNested")?,
                        num_params: small(t.num_params, "numParams")?,
                        is_unsafe: t.is_unsafe,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let ctor_vals = ctors
                .into_iter()
                .map(|c| {
                    Ok(Constructor {
                        name: c.name,
                        uparams: c.lparams,
                        ty: c.ty,
                        is_unsafe: c.is_unsafe,
                        cidx: small(c.cidx, "cidx")?,
                        num_params: small(c.num_params, "numParams")?,
                        num_fields: small(c.num_fields, "numFields")?,
                        induct: c.induct,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let rec_vals = recs
                .into_iter()
                .map(|r| {
                    Ok(Recursor {
                        name: r.name,
                        uparams: r.lparams,
                        ty: r.ty,
                        is_unsafe: r.is_unsafe,
                        num_params: small(r.num_params, "numParams")?,
                        num_indices: small(r.num_indices, "numIndices")?,
                        num_motives: small(r.num_motives, "numMotives")?,
                        num_minors: small(r.num_minors, "numMinors")?,
                        rules: r
                            .rules
                            .into_iter()
                            .map(|x| Ok(RecursorRule { ctor: x.ctor, nfields: small(x.nfields, "nfields")?, rhs: x.rhs }))
                            .collect::<Result<Vec<_>, String>>()?,
                        all: r.all,
                        k: r.k,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            (V::Inductive { ind_vals, ctor_vals, rec_vals }, None)
        }
    };
    Ok(ExportJsonObject { val, i })
}

/// All records for `decls`, in export order (no meta record).
pub fn records<'a>(
    arena: &'a margin_canon::Arena,
    decls: &[&'a margin_canon::Decl],
) -> Result<Vec<ExportJsonObject<'a>>, String> {
    let mut out = Vec::new();
    let mut failure: Option<String> = None;
    margin_canon::lean4export::export_records(arena, decls, &mut |r| match convert(r) {
        Ok(o) => {
            out.push(o);
            Ok(())
        }
        Err(e) => {
            failure = Some(e.clone());
            Err(margin_canon::lean4export::ExportError(e))
        }
    })
    .map_err(|e| failure.unwrap_or(e.0))?;
    Ok(out)
}

/// The equivalence the records route rests on: for every record of `decls`, nanoda's serde
/// parse of the JSON line Margin writes for it equals [`convert`] of it (or both fail).
/// Returns the number of records compared.
pub fn check_equivalent(arena: &margin_canon::Arena, decls: &[&margin_canon::Decl]) -> Result<usize, String> {
    let mut n = 0usize;
    let mut failure: Option<String> = None;
    let res = margin_canon::lean4export::export_records(arena, decls, &mut |r| {
        let fail = |m: String| Err(margin_canon::lean4export::ExportError(m));
        let line = margin_canon::lean4export::json_line(&r);
        let direct = convert(r.clone());
        match (line, direct) {
            (Ok(line), Ok(direct)) => match serde_json::from_str::<ExportJsonObject>(line.trim_end()) {
                Ok(parsed) if parsed == direct => {}
                Ok(parsed) => {
                    failure = Some(format!("record {n} differs:\n json:   {parsed:?}\n direct: {direct:?}"));
                    return fail(String::new());
                }
                // serde rejects the line but the records route accepts the record: a range
                // check is missing here.
                Err(e) => {
                    failure = Some(format!("record {n}: serde rejects `{}` ({e}) but convert accepts it", line.trim_end()));
                    return fail(String::new());
                }
            },
            (Err(_), Err(_)) => {}
            (Ok(line), Err(e)) => {
                // The JSON route may still reject it in serde; then both routes reject.
                if serde_json::from_str::<ExportJsonObject>(line.trim_end()).is_ok() {
                    failure = Some(format!("record {n}: convert rejects ({e}) what the JSON route accepts"));
                    return fail(String::new());
                }
            }
            (Err(e), Ok(_)) => {
                failure = Some(format!("record {n}: writer rejects ({}) what convert accepts", e.0));
                return fail(String::new());
            }
        }
        n += 1;
        Ok(())
    });
    match (res, failure) {
        (_, Some(f)) => Err(f),
        (Err(e), None) => Err(e.0),
        (Ok(()), None) => Ok(n),
    }
}
