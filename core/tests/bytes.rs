//! The encoder against the byte vectors of the model (`Formats/Vectors.lean` and
//! `Formats/Draft/CE.lean`), which Lean's kernel checks.
use margin_core::ce::*;
use margin_core::data::{Journal, Use};
use margin_core::encode::{self, KernelId};
use margin_core::table::{decl_ok, expr_ok};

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
    let ty = Expr { nodes: vec![Node::Sort(Level::Succ(Box::new(Level::Zero)))] };
    let d = Decl::Axiom(ConstVal { name: nat(), lparams: vec![], ty }, false);
    assert_eq!(enc(|out| encode::decl(&d, out)), [0, 1, 0, 3, 0x4e, 0x61, 0x74, 0, 1, 1, 1, 0, 0]);
}

fn f() -> Node {
    Node::Const(Name::Str(Box::new(Name::Anonymous), b"f".to_vec()), vec![])
}

fn ok(nodes: Vec<Node>) -> bool {
    expr_ok(&Expr { nodes })
}

/// `(f x) (f x)`: `f x` is written once (the example of `Formats/Draft/Table.lean`; there,
/// names are bare strings).
#[test]
fn sharing() {
    let e = Expr { nodes: vec![Node::BVar(0), f(), Node::App(1, 0), Node::App(2, 2)] };
    assert!(expr_ok(&e));
    let name = [1, 0, 1, 0x66];
    let bytes = [&[4, 0, 0, 2][..], &name, &[0, 3, 1, 0, 3, 2, 2]].concat();
    assert_eq!(enc(|out| encode::expr(&e, out)), bytes);
}

/// Every other table of a term is refused.
#[test]
fn tables() {
    use Node::*;
    assert!(ok(vec![BVar(0)]));
    assert!(ok(vec![BVar(0), f(), App(1, 0)]));
    assert!(ok(vec![BVar(0), BVar(1), Lam(0, 1), Let(0, 1, 2, false)]));
    assert!(!ok(vec![]), "empty");
    assert!(!ok(vec![f(), BVar(0), App(0, 1)]), "order, by bytes");
    assert!(!ok(vec![BVar(0), App(0, 0), BVar(1), App(1, 2)]), "order, by height");
    assert!(!ok(vec![BVar(0), BVar(0), App(0, 1)]), "a duplicate");
    assert!(!ok(vec![BVar(0), App(0, 0), App(0, 0), App(1, 2)]), "a duplicate inside");
    assert!(!ok(vec![BVar(0), BVar(1), App(0, 0)]), "a node that is not used");
    assert!(!ok(vec![BVar(0), App(0, 0), Lam(0, 0)]), "two roots");
    assert!(!ok(vec![App(1, 1), BVar(0)]), "a forward reference");
    assert!(!ok(vec![BVar(0), App(0, 1)]), "a node in itself");
    assert!(!ok(vec![BVar(0), App(0, u32::MAX)]), "a reference to nothing");
}

/// `decl_ok` looks at each term of a declaration.
#[test]
fn declarations() {
    let good = || Expr { nodes: vec![BVar(0)] };
    let bad = || Expr { nodes: vec![BVar(0), BVar(0)] };
    let c = |ty| ConstVal { name: nat(), lparams: vec![], ty };
    let ind = |t, k| {
        let ctors = vec![Ctor { name: nat(), ty: k }];
        Decl::Induct(vec![], 0, vec![IndType { name: nat(), ty: t, ctors }], false)
    };
    use Node::BVar;
    let all = |ty: &dyn Fn() -> Expr, v: &dyn Fn() -> Expr| {
        [
            Decl::Defn(c(ty()), v(), Hints::Abbrev, Safety::Safe, vec![]),
            Decl::Thm(c(ty()), v(), vec![]),
            Decl::Opaque(c(ty()), v(), false, vec![]),
            ind(ty(), v()),
        ]
    };
    assert!(all(&good, &good).iter().all(decl_ok));
    assert!(!all(&bad, &good).iter().any(decl_ok));
    assert!(!all(&good, &bad).iter().any(decl_ok));
    assert!(decl_ok(&Decl::Axiom(c(good()), false)) && decl_ok(&Decl::Quot));
    assert!(!decl_ok(&Decl::Axiom(c(bad()), false)));
    assert!(!decl_ok(&Decl::Stmt(StmtKind::Thm, c(bad()))));
}

/// The names of a term are those of its nodes, each once.
#[test]
fn refs() {
    let n = |s: &str| Name::Str(Box::new(Name::Anonymous), s.as_bytes().to_vec());
    let e = Expr {
        nodes: vec![
            f(),
            Node::Lit(Literal::Nat(vec![1])),
            Node::App(0, 1),
            Node::Proj(n("S"), 0, 2),
            Node::App(2, 3),
        ],
    };
    assert!(expr_ok(&e));
    let mut out = vec![];
    add_refs(&e, &mut out);
    assert!(
        out.len() == 3
            && name_eq(&out[0], &n("f"))
            && name_eq(&out[1], &n("Nat"))
            && name_eq(&out[2], &n("S"))
    );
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
