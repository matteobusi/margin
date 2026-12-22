//! The encoder against the byte vectors of the model (`Formats/Vectors.lean` and
//! `Formats/Draft/CE.lean`), which Lean's kernel checks.
use margin_core::ce::*;
use margin_core::data::{Journal, Use};
use margin_core::encode::{self, KernelId};

fn enc(f: impl Fn(&mut Vec<u8>)) -> Vec<u8> {
    let mut out = Vec::new();
    f(&mut out);
    out
}

fn str(s: &str) -> Vec<u8> {
    [vec![s.len() as u8], s.as_bytes().to_vec()].concat()
}

fn nat() -> Name {
    Name::Str(Box::new(Name::Anonymous), b"Nat".to_vec())
}

#[test]
fn numbers() {
    let uvar = |n| enc(|out| encode::uvar(n, out));
    assert_eq!(uvar(0), [0x00]);
    assert_eq!(uvar(127), [0x7f]);
    assert_eq!(uvar(128), [0x80, 0x01]);
    assert_eq!(uvar(300), [0xac, 0x02]);
    assert_eq!(uvar(u64::MAX), [[0xff; 9].to_vec(), vec![1]].concat());
    assert_eq!(enc(|out| encode::u32_le(0x01020304, out)), [4, 3, 2, 1]);
    assert_eq!(enc(|out| encode::literal(&Literal::Nat(vec![0x2c, 1]), out)), [0, 2, 0x2c, 1]);
}

#[test]
fn declaration() {
    assert_eq!(enc(|out| encode::name(&nat(), out)), [1, 0, 3, 0x4e, 0x61, 0x74]);
    let ty = Expr::Sort(Level::Succ(Box::new(Level::Zero)));
    let d = Decl::Axiom(ConstVal { name: nat(), lparams: vec![], ty }, false);
    assert_eq!(enc(|out| encode::decl(&d, out)), [0, 1, 0, 3, 0x4e, 0x61, 0x74, 0, 1, 1, 0, 0]);
}

/// The journal `J` of `Formats/Vectors.lean`, and its bytes `JBytes`.
#[test]
fn journal() {
    let dg = |b| [b; 32];
    let j = Journal {
        self_id: dg(1),
        kernels: vec![KernelId {
            name: b"lean4".to_vec(),
            version: b"v4.20.0".to_vec(),
            source: [2; 20],
            patches: dg(0),
            config: dg(3),
        }],
        env: dg(4),
        owner: dg(5),
        uses: vec![Use { iface: dg(6), module: b"Dep".to_vec(), owner: dg(7) }],
        module: b"M".to_vec(),
        is_public: true,
        note: vec![],
        iface: dg(8),
        size: 2,
    };
    let bytes = [
        b"MJ1".to_vec(),
        dg(1).to_vec(),
        vec![1],
        str("lean4"),
        str("v4.20.0"),
        vec![2; 20],
        dg(0).to_vec(),
        dg(3).to_vec(),
        dg(4).to_vec(),
        dg(5).to_vec(),
        vec![1],
        dg(6).to_vec(),
        str("Dep"),
        dg(7).to_vec(),
        str("M"),
        vec![1, 0],
        dg(8).to_vec(),
        vec![2],
    ]
    .concat();
    assert_eq!(enc(|out| encode::journal(&j, out)), bytes);
}
