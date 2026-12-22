use margin_prover::{build, export::read, name, show, Env, Job};
fn main() {
    let all = read(&include_bytes!("../tests/demo.ndjson")[..]).unwrap();
    let demo = ["secret_helper", "double", "double_comm"];
    let (own, env): (Vec<_>, Vec<_>) = all.into_iter().filter(|x| show(&x.names[0]) != "bad_claim").partition(|x| demo.contains(&show(&x.names[0]).as_str()));
    let env = Env::new(env).unwrap();
    let r = build(Job { image: [0; 32], env: &env, own, deps: &[], exports: vec![name("double_comm")], secret: &[1; 32], module: "", note: "", public: true, salt: [0; 32] }).unwrap().run;
    let n = |x: Vec<u8>| x.len();
    println!("items {} ({} bytes), hints {} bytes, own {}, env proofs {}", r.input.items.len(), n(postcard::to_allocvec(&r.input.items).unwrap()), n(postcard::to_allocvec(&r.hints).unwrap()), n(postcard::to_allocvec(&r.input.own).unwrap()), n(postcard::to_allocvec(&r.input.env_proofs).unwrap()));
    for (x, i) in r.input.items.iter().map(|x| (x, n(postcard::to_allocvec(x).unwrap()))) { if i > 8000 { println!("{} {i}", show(&x.names[0])) } }
}
