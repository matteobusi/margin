//! The guest in the zkVM's executor (no proof): the module of `prover/tests/Demo.lean`.
use margin_host::{execute, image};
use margin_prover::export::{read, Exported};
use margin_prover::{build, name, show, Built, Env, Job};
use margin_run::journal_bytes;
use risc0_zkvm::{FakeReceipt, InnerReceipt, Receipt, ReceiptClaim};

fn built(own: &[&str], export: &str) -> Built {
    let all = read(&include_bytes!("../../../prover/tests/demo.ndjson")[..]).unwrap();
    let demo = ["secret_helper", "double", "double_comm", "bad_claim"];
    let (mine, env): (Vec<_>, Vec<_>) = all.into_iter().partition(|x| demo.contains(&show(&x.names[0]).as_str()));
    let env = Env::new(env).unwrap();
    let own = mine.into_iter().filter(|x| own.contains(&show(&x.names[0]).as_str())).collect();
    let job = Job {
        image: image(),
        env: &env,
        own,
        deps: &[],
        exports: vec![name(export)],
        secret: &[1; 32],
        module: "Demo",
        note: "",
        public: true,
        salt: [9; 32],
    };
    build(job).unwrap()
}

fn honest_run() -> Built {
    built(&["secret_helper", "double", "double_comm"], "double_comm")
}

#[test]
fn honest() {
    let b = honest_run();
    let (journal, cycles) = execute(&b.run, &[]).unwrap();
    println!("double_comm: {cycles} cycles");
    assert_eq!(journal, journal_bytes(&b.module.journal));
}

#[test]
fn sorry_is_refused() {
    let e = execute(&built(&["bad_claim"], "bad_claim").run, &[]).unwrap_err();
    assert!(e.contains("AxiomsOK"), "{e}");
}

/// Bob's development builds on Ann's module. The receipt of Ann's module is a fake one: the
/// executor takes it, and a proof would not.
#[test]
fn dependency() {
    let all = read(&include_bytes!("../../../prover/tests/demo.ndjson")[..]).unwrap();
    let is = |n: &'static str| move |x: &Exported| show(&x.names[0]) == n;
    let ann_own: Vec<_> = all.iter().filter(|x| is("double")(x) || is("secret_helper")(x)).cloned().collect();
    let bob_own: Vec<_> = all.iter().filter(|x| is("double_comm")(x)).cloned().collect();
    let demo = ["secret_helper", "double", "double_comm", "bad_claim"];
    let env = all.into_iter().filter(|x| !demo.contains(&show(&x.names[0]).as_str())).collect();
    let env = Env::new(env).unwrap();
    let job = |own, deps, secret, public| Job {
        image: image(),
        env: &env,
        own,
        deps,
        exports: if public { vec![name("double_comm")] } else { vec![name("double"), name("secret_helper")] },
        secret,
        module: "Demo",
        note: "",
        public,
        salt: [9; 32],
    };
    let mut ann = build(job(ann_own, &[], &[1; 32], false)).unwrap();
    let (journal, _) = execute(&ann.run, &[]).unwrap();
    let receipt = |journal: Vec<u8>| {
        let claim = ReceiptClaim::ok(image(), journal.clone());
        Receipt::new(InnerReceipt::Fake(FakeReceipt::new(claim)), journal)
    };
    ann.module.approve(&[1; 32]);
    let deps = [ann.module];
    let bob = build(job(bob_own, &deps, &[2; 32], true)).unwrap();
    assert!(execute(&bob.run, &[]).is_err());
    assert!(execute(&bob.run, &[receipt(b"another journal".to_vec())]).is_err());
    let (got, _) = execute(&bob.run, &[receipt(journal)]).unwrap();
    assert_eq!(got, journal_bytes(&bob.module.journal));
}
