//! Adversarial tests of the checker pipeline with the real kernel (roadmap Phase 0.4).
//!
//! The prover controls the whole guest input. Each test starts from a real input that
//! `margin prepare` made from `data/Demo.lean` over the Lean v4.36.0 `Init` environment
//! (claim `double_comm`), changes it the way a cheating prover could, and checks that the
//! pipeline either rejects it or commits a journal that says exactly what was checked.
//!
//! Regenerate the fixtures after a change to the input format: see `data/README.md`.

use margin_canon::{decode_decl_trusted, encode_decl, Arena, Decl, ExprId, ExprNode, Name, Safety};
use margin_checker::{run, CheckError, Opening, Output, ProverInput, RunResult};
use margin_journal::Journal;
use margin_kernel_nanoda::NanodaKernel;

const GOOD: &[u8] = include_bytes!("data/double_comm.input.bin");
const BAD: &[u8] = include_bytes!("data/bad_claim.input.bin");

fn good() -> ProverInput {
    ProverInput::decode(GOOD).unwrap()
}

fn check(input: &ProverInput) -> Result<RunResult, CheckError> {
    run(input, &mut NanodaKernel::default())
}

fn journal(input: &ProverInput) -> Journal {
    match check(input).expect("accepted").output {
        Output::Final(j) => j,
        Output::Module(_) => panic!("expected a claim journal"),
    }
}

fn n(s: &str) -> Name {
    Name::from_dotted(s)
}

/// Index and decoded form of the user declaration named `name`.
fn user_decl(input: &ProverInput, arena: &mut Arena, name: &str) -> (usize, Decl) {
    for (i, bytes) in input.user_decls.iter().enumerate() {
        let d = decode_decl_trusted(bytes, arena).unwrap();
        if d.key() == n(name) {
            return (i, d);
        }
    }
    panic!("no user declaration {name}")
}

/// Replace user declaration `name` by `f(decl)`.
fn edit_user(input: &mut ProverInput, name: &str, f: impl FnOnce(&mut Arena, Decl) -> Decl) {
    let mut arena = Arena::new();
    let (i, d) = user_decl(input, &mut arena, name);
    let d = f(&mut arena, d);
    input.user_decls[i] = encode_decl(&arena, &d);
}

fn statement_names(j: &Journal) -> Vec<Name> {
    j.stmt_cone.iter().map(|b| decode_decl_trusted(b, &mut Arena::new()).unwrap().key()).collect()
}

/// Under `ty`'s leading Pis, the equation `@Eq T lhs rhs`: returns (binders, T, lhs, rhs).
fn split_eq(arena: &Arena, mut ty: ExprId) -> (Vec<ExprId>, ExprId, ExprId, ExprId) {
    let mut binders = Vec::new();
    while let ExprNode::Pi(b, body) = arena.get(ty) {
        binders.push(*b);
        ty = *body;
    }
    let ExprNode::App(f, rhs) = arena.get(ty).clone() else { panic!("not an equation") };
    let ExprNode::App(f, lhs) = arena.get(f).clone() else { panic!("not an equation") };
    let ExprNode::App(_eq, t) = arena.get(f).clone() else { panic!("not an equation") };
    (binders, t, lhs, rhs)
}

fn rebuild_eq(arena: &mut Arena, ty: ExprId, binders: &[ExprId], t: ExprId, lhs: ExprId, rhs: ExprId) -> ExprId {
    let mut e = ty;
    for _ in binders {
        let ExprNode::Pi(_, body) = arena.get(e) else { unreachable!() };
        e = *body;
    }
    let ExprNode::App(f, _) = arena.get(e).clone() else { unreachable!() };
    let ExprNode::App(f, _) = arena.get(f).clone() else { unreachable!() };
    let ExprNode::App(eq, _) = arena.get(f).clone() else { unreachable!() };
    let body = arena.app(eq, t);
    let body = arena.app(body, lhs);
    let mut body = arena.app(body, rhs);
    for b in binders.iter().rev() {
        body = arena.pi("", *b, body);
    }
    body
}

// ---- baseline ------------------------------------------------------------------------

#[test]
fn baseline_is_accepted_and_reveals_only_the_statement() {
    let j = journal(&good());
    assert_eq!(j.claims.len(), 1);
    let claim = decode_decl_trusted(&j.claims[0], &mut Arena::new()).unwrap();
    assert!(matches!(claim, Decl::Statement { .. }));
    assert_eq!(claim.key(), n("double_comm"));
    // `double` is in the statement; the private helper is not.
    assert_eq!(statement_names(&j), vec![n("double")]);
    for a in &j.axioms {
        assert!(margin_checker::policy::ALLOWED_AXIOMS.contains(&a.to_string().as_str()), "{a}");
    }
}

// ---- a claim that differs from what was checked ----------------------------------------

#[test]
fn false_statement_with_the_real_proof_is_rejected() {
    // double (a + b) = double a: false, and the proof does not fit it.
    let mut input = good();
    edit_user(&mut input, "double_comm", |arena, d| {
        let Decl::Theorem { name, lparams, ty, val } = d else { panic!() };
        let (binders, t, lhs, _) = split_eq(arena, ty);
        let ExprNode::App(double, _) = arena.get(lhs).clone() else { panic!() };
        let a = arena.bvar(1);
        let rhs = arena.app(double, a);
        let ty = rebuild_eq(arena, ty, &binders, t, lhs, rhs);
        Decl::Theorem { name, lparams, ty, val }
    });
    assert!(matches!(check(&input), Err(CheckError::Kernel { .. })));
}

#[test]
fn proof_of_another_statement_is_rejected() {
    // The helper's proof as the proof of the claim.
    let mut input = good();
    let mut arena = Arena::new();
    let (_, helper) = user_decl(&input, &mut arena, "secret_helper");
    let Decl::Theorem { val: helper_val, .. } = helper else { panic!() };
    let (i, claim) = user_decl(&input, &mut arena, "double_comm");
    let Decl::Theorem { name, lparams, ty, .. } = claim else { panic!() };
    input.user_decls[i] = encode_decl(&arena, &Decl::Theorem { name, lparams, ty, val: helper_val });
    assert!(matches!(check(&input), Err(CheckError::Kernel { .. })));
}

#[test]
fn changed_definition_is_what_the_journal_shows() {
    // The proof does not unfold `double`, so a different body still checks. The journal
    // must then show the body that was checked (fun x => x), not the original.
    let mut input = good();
    let mut shown = None;
    edit_user(&mut input, "double", |arena, d| {
        let Decl::Definition { name, lparams, ty, val, hints, safety } = d else { panic!() };
        let ExprNode::Lam(nat, _) = arena.get(val).clone() else { panic!() };
        let x = arena.bvar(0);
        let id = arena.lam("x", nat, x);
        let d = Decl::Definition { name, lparams, ty, val: id, hints, safety };
        shown = Some(encode_decl(arena, &d));
        d
    });
    let j = journal(&input);
    assert_eq!(j.stmt_cone, vec![shown.unwrap()]);
}

#[test]
fn claim_must_be_a_user_theorem() {
    for (claim, want) in [
        ("double", "ClaimNotTheorem"),
        ("nope", "ClaimNotFound"),
        ("Nat.add_comm", "ClaimFromEnvironment"),
    ] {
        let mut input = good();
        input.claimed = vec![n(claim)];
        let err = check(&input).unwrap_err();
        assert!(format!("{err:?}").starts_with(want), "{claim}: {err:?}");
    }
}

// ---- names -----------------------------------------------------------------------------

#[test]
fn duplicate_user_declaration_is_rejected() {
    let mut input = good();
    let mut arena = Arena::new();
    let (i, _) = user_decl(&input, &mut arena, "double");
    let copy = input.user_decls[i].clone();
    input.user_decls.insert(i + 1, copy);
    assert!(matches!(check(&input), Err(CheckError::DuplicateName(x)) if x == n("double")));
}

#[test]
fn user_declaration_shadowing_the_environment_is_rejected() {
    // Redefine an environment constant that the claim's proof uses.
    let mut input = good();
    edit_user(&mut input, "secret_helper", |_, d| {
        let Decl::Theorem { lparams, ty, val, .. } = d else { panic!() };
        Decl::Theorem { name: n("Nat.add_comm"), lparams, ty, val }
    });
    let err = check(&input).unwrap_err();
    assert!(matches!(err, CheckError::DuplicateName(ref x) if *x == n("Nat.add_comm")), "{err:?}");
}

#[test]
fn reference_to_an_unopened_constant_is_rejected() {
    let mut input = good();
    edit_user(&mut input, "double", |arena, d| {
        let Decl::Definition { name, lparams, ty, hints, safety, .. } = d else { panic!() };
        let val = arena.cnst("Margin.notInTheEnvironment", vec![]);
        Decl::Definition { name, lparams, ty, val, hints, safety }
    });
    assert!(matches!(check(&input), Err(CheckError::UnknownConstant { .. })));
}

// ---- axioms, sorry, unsafe -------------------------------------------------------------

#[test]
fn sorry_is_rejected() {
    let input = ProverInput::decode(BAD).unwrap();
    assert!(matches!(check(&input), Err(CheckError::Forbidden { constant, .. }) if constant == n("sorryAx")));
}

#[test]
fn sorry_hidden_by_dropping_its_axiom_set_is_rejected() {
    // Claim that `sorryAx` (an environment axiom) depends on nothing.
    let mut input = ProverInput::decode(BAD).unwrap();
    let mut hidden = false;
    for e in &mut input.env_decls {
        if e.axioms.contains(&n("sorryAx")) {
            e.axioms.clear();
            hidden = true;
        }
    }
    assert!(hidden);
    assert!(matches!(check(&input), Err(CheckError::BadInclusion(_))));
}

#[test]
fn user_axioms_are_rejected() {
    let mut input = good();
    edit_user(&mut input, "secret_helper", |_, d| {
        let Decl::Theorem { name, lparams, ty, .. } = d else { panic!() };
        Decl::Axiom { name, lparams, ty, is_unsafe: false }
    });
    assert!(matches!(check(&input), Err(CheckError::UserAxiom(x)) if x == n("secret_helper")));
}

#[test]
fn unsafe_declarations_are_rejected() {
    let mut input = good();
    edit_user(&mut input, "double", |_, d| {
        let Decl::Definition { name, lparams, ty, val, hints, .. } = d else { panic!() };
        Decl::Definition { name, lparams, ty, val, hints, safety: Safety::Unsafe }
    });
    assert!(matches!(check(&input), Err(CheckError::UnsafeDecl(_))));

    let mut input = good();
    edit_user(&mut input, "secret_helper", |_, d| {
        let Decl::Theorem { name, lparams, ty, val } = d else { panic!() };
        Decl::Opaque { name, lparams, ty, val, is_unsafe: true }
    });
    assert!(matches!(check(&input), Err(CheckError::UnsafeDecl(_))));
}

fn partial_input() -> ProverInput {
    let mut input = good();
    edit_user(&mut input, "double", |_, d| {
        let Decl::Definition { name, lparams, ty, val, hints, .. } = d else { panic!() };
        Decl::Definition { name, lparams, ty, val, hints, safety: Safety::Partial }
    });
    input
}

/// Runs in a child process (see `partial_definitions_are_rejected`).
#[test]
fn partial_definitions_child() {
    if std::env::var_os("MARGIN_TEST_CHILD").is_none() {
        return;
    }
    // Reaching this line with Ok would mean the partial definition was accepted.
    let r = check(&partial_input());
    assert!(r.is_err(), "partial definition accepted");
    std::process::exit(3);
}

#[test]
fn partial_definitions_are_rejected() {
    // The checker leaves partial definitions to the kernel. nanoda rejects them (#93) by
    // exiting the process with status 2, so in the guest the receipt would end with
    // `Halted(2)`, which `Receipt::verify` rejects (it requires `Halted(0)`). Run the check
    // in a child process: status 2 (nanoda's exit) or 3 (a rejection) are both fine.
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["partial_definitions_child", "--exact", "--nocapture", "--test-threads=1"])
        .env("MARGIN_TEST_CHILD", "1")
        .status()
        .unwrap();
    assert!(matches!(status.code(), Some(2) | Some(3)), "{status:?}");
}

#[test]
fn statements_in_the_input_are_rejected() {
    let mut input = good();
    edit_user(&mut input, "secret_helper", |_, d| {
        let Decl::Theorem { name, lparams, ty, .. } = d else { panic!() };
        Decl::Statement { name, lparams, ty }
    });
    assert!(matches!(check(&input), Err(CheckError::StatementInInput)));
}

// ---- environment openings --------------------------------------------------------------

#[test]
fn tampered_environment_declaration_is_rejected() {
    let base = good();
    for i in [0, base.env_decls.len() / 2, base.env_decls.len() - 1] {
        let mut input = good();
        match &mut input.env_decls[i].opening {
            Opening::Full { bytes, .. } => *bytes.last_mut().unwrap() ^= 1,
            Opening::Header { header, .. } => *header.last_mut().unwrap() ^= 1,
        }
        assert!(check(&input).is_err(), "entry {i}");
    }
}

#[test]
fn reordered_dropped_or_rerooted_environment_is_rejected() {
    let mut input = good();
    input.env_decls.swap(0, 1);
    assert!(matches!(check(&input), Err(CheckError::BadInclusion(_))));

    let mut input = good();
    input.env_decls.pop();
    assert!(check(&input).is_err());

    let mut input = good();
    input.env_root[0] ^= 1;
    assert!(matches!(check(&input), Err(CheckError::BadInclusion(_))));
}

#[test]
fn changed_axiom_set_in_the_environment_is_rejected() {
    let mut input = good();
    let e = &mut input.env_decls[0];
    e.axioms.push(n("zzz.extra"));
    assert!(matches!(check(&input), Err(CheckError::BadInclusion(_))));
}

// ---- encodings -------------------------------------------------------------------------

#[test]
fn truncated_or_padded_input_does_not_decode() {
    assert!(ProverInput::decode(&GOOD[..GOOD.len() - 1]).is_err());
    let mut padded = GOOD.to_vec();
    padded.push(0);
    assert!(ProverInput::decode(&padded).is_err());
    assert_eq!(good().encode(), GOOD, "the fixture is canonical");
}
