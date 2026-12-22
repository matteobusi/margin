//! `theorem EXPORT NAME DIR`: a private module with the one theorem `NAME` of a Lean export, over
//! the rest of the export as its environment, with a public test key. It runs the guest and writes
//! `DIR/input.bin` for `margin-prove`; or, if `DIR/receipt.bin` is there, checks that it is of this
//! run. To measure: it checks no trust lists.
use margin_prover::export::read;
use margin_prover::{build, name, show, Env, Job};
use risc0_zkvm::Receipt;
use std::path::Path;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, export, theorem, dir] = &args[..] else { panic!("usage: theorem EXPORT NAME DIR") };
    let mut all = read(std::io::BufReader::new(std::fs::File::open(export).unwrap())).unwrap();
    let at = all.iter().position(|x| show(&x.names[0]) == *theorem).expect("the export has no such theorem");
    let own = vec![all.remove(at)];
    let env = Env::new(all).unwrap();
    let job = Job {
        image: margin_host::image(),
        env: &env,
        own,
        deps: &[],
        exports: vec![name(theorem)],
        secret: &[1; 32],
        module: "Theorem",
        note: "",
        public: true,
        salt: [9; 32],
    };
    let run = build(job).unwrap().run;
    let journal = margin_run::journal_bytes(&run.journal);
    let dir = Path::new(dir);
    match std::fs::read(dir.join("receipt.bin")) {
        Ok(b) => {
            let receipt: Receipt = bincode::deserialize(&b).unwrap();
            receipt.verify(image_id()).unwrap();
            assert_eq!(receipt.journal.bytes, journal, "the receipt is of another run");
            println!("{theorem}: the receipt is of this run, and verifies");
        }
        Err(_) => {
            let (out, cycles) = margin_host::execute(&run, &[]).unwrap();
            assert_eq!(out, journal);
            std::fs::create_dir_all(dir).unwrap();
            std::fs::write(dir.join("input.bin"), margin_host::input_bytes(&run).unwrap()).unwrap();
            println!("{theorem}: {} declarations opened, {cycles} cycles", run.input.env_proofs.len());
        }
    }
}

fn image_id() -> [u32; 8] {
    margin_guest_methods::MARGIN_GUEST_ID
}
