//! Runs with the real host, natively: hashes, nanoda, signatures. The receipts are a table.
use margin_core::encode::Digest;
use margin_prover::export::{read, Exported};
use margin_prover::{build, name, show, Built, Env, Job, Module};
use margin_run::{journal_bytes, run, RunInput};

const IMAGE: Digest = [7; 32];
const ANN: [u8; 32] = [1; 32];
const BOB: [u8; 32] = [2; 32];

/// `Demo.lean`: the environment, and the module's declarations.
fn demo() -> (Env, Vec<Exported>) {
    let all = read(&include_bytes!("demo.ndjson")[..]).unwrap();
    let own = ["secret_helper", "double", "double_comm", "bad_claim"];
    let (own, env): (Vec<_>, Vec<_>) = all.into_iter().partition(|x| {
        let n = show(&x.names[0]);
        own.contains(&n.as_str()) || n.starts_with("double.")
    });
    (Env::new(env).unwrap(), own)
}

fn job<'a>(env: &'a Env, own: Vec<Exported>, deps: &'a [Module], exports: &[&str]) -> Job<'a> {
    let exports = exports.iter().map(|n| name(n)).collect();
    Job { image: IMAGE, env, own, deps, exports, secret: &ANN, module: "Demo", note: "", public: true, salt: [9; 32] }
}

fn pick(own: &[Exported], names: &[&str]) -> Vec<Exported> {
    own.iter().filter(|x| names.contains(&show(&x.names[0]).as_str())).cloned().collect()
}

fn go(run_input: RunInput, receipts: &[Vec<u8>]) -> Result<Vec<u8>, String> {
    run(run_input, |image, j| *image == IMAGE && receipts.iter().any(|r| r == j))
}

#[test]
fn one_module() {
    let (env, own) = demo();
    let good = pick(&own, &["secret_helper", "double", "double_comm"]);
    let Built { run, module } = build(job(&env, good, &[], &["double_comm"])).unwrap();
    // The interface has the claim and the definition that it mentions, not the helper.
    let shown: Vec<_> = module.openings.iter().map(|o| show(&o.item.names[0])).collect();
    assert_eq!(shown, ["double", "double_comm"]);
    assert_eq!(go(run, &[]).unwrap(), journal_bytes(&module.journal));
}

#[test]
fn sorry_is_refused() {
    let (env, own) = demo();
    let bad = build(job(&env, pick(&own, &["bad_claim"]), &[], &["bad_claim"])).unwrap();
    assert_eq!(go(bad.run, &[]).unwrap_err(), "AxiomsOK");
}

/// What the formats want and the core does not check.
#[test]
fn formats() {
    let (env, own) = demo();
    let good = || build(job(&env, pick(&own, &["double"]), &[], &["double"])).unwrap().run;
    let refused = |change: fn(&mut RunInput), why: &str| {
        let mut r = good();
        change(&mut r);
        assert!(go(r, &[]).unwrap_err().contains(why));
    };
    go(good(), &[]).unwrap();
    refused(|r| r.journal.note = vec![0xff], "UTF-8");
    refused(|r| r.journal.kernels.push(margin_nanoda::id()), "kernels are not sorted");
    refused(|r| r.input.items[0].axioms = vec![name("b"), name("a")], "axioms are not sorted");
}

/// Ann's module has `double`; Bob's development builds on it.
#[test]
fn two_owners() {
    let (env, own) = demo();
    let first = pick(&own, &["secret_helper", "double"]);
    let built = build(Job { public: false, module: "Double", ..job(&env, first, &[], &["double", "secret_helper"]) });
    let Built { run, module: mut ann } = built.unwrap();
    let receipt = go(run, &[]).unwrap();

    let second = || pick(&own, &["double_comm"]);
    let bob = |deps| build(Job { secret: &BOB, ..job(&env, second(), deps, &["double_comm"]) }).unwrap();
    let deps = [ann.clone()];
    assert_eq!(go(bob(&deps).run, std::slice::from_ref(&receipt)).unwrap_err(), "DepApprovals");
    ann.approve(&ANN);
    let deps = [ann];
    assert_eq!(go(bob(&deps).run, &[]).unwrap_err(), "DepReceipts");
    let Built { run, module } = bob(&deps);
    assert_eq!(module.journal.uses.len(), 1);
    go(run, &[receipt]).unwrap();
}

/// nanoda refuses a wrong proof, and wrong hints.
#[test]
fn nanoda_decides() {
    use margin_core::ce::Decl;
    use margin_nanoda::Hint;
    let (env, own) = demo();
    let good = pick(&own, &["secret_helper", "double", "double_comm"]);
    let refused = |what: &str, r: RunInput| {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| go(r, &[])));
        assert!(!matches!(r, Ok(Ok(_))), "accepted: {what}");
        assert!(r.is_err() || r.unwrap().unwrap_err() == "KernelsAccept");
    };

    let mut wrong = good.clone();
    let at = |n| good.iter().position(|x| show(&x.names[0]) == n).unwrap();
    let Decl::Thm(_, helper, _) = good[at("secret_helper")].decl.clone() else { panic!() };
    let Decl::Thm(_, proof, _) = &mut wrong[at("double_comm")].decl else { panic!() };
    *proof = helper;
    refused("proof", build(job(&env, wrong, &[], &["double_comm"])).unwrap().run);

    type Change = fn(&mut margin_nanoda::BlockHint);
    let changes: [Change; 8] = [
        |b| b.types[0].indices += 1,
        |b| b.types[0].is_rec = !b.types[0].is_rec,
        |b| b.types[0].nested += 1,
        |b| b.fields[0] += 1,
        |b| b.recs[0].minors += 1,
        |b| b.recs[0].k = !b.recs[0].k,
        |b| b.recs[0].rules[0].fields += 1,
        |b| b.recs[0].ty = b.recs[0].rules[0].rhs.clone(),
    ];
    for (i, change) in changes.into_iter().enumerate() {
        let mut run = build(job(&env, good.clone(), &[], &["double_comm"])).unwrap().run;
        let blocks = run.hints.iter_mut().filter_map(|h| if let Hint::Block(b) = h { Some(b) } else { None });
        change(blocks.last().unwrap());
        refused(&format!("change {i}"), run);
    }
}
