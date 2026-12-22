//! The guest in the zkVM's executor (no proof): the module of `prover/tests/Demo.lean`.
use margin_host::{execute, image};
use margin_prover::export::read;
use margin_prover::{build, name, show, Built, Env, Job};
use margin_run::journal_bytes;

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
