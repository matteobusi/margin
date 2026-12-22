use risc0_build::{embed_methods_with_options, DockerOptionsBuilder, GuestOptionsBuilder};
use std::collections::HashMap;

fn main() {
    let mut options = GuestOptionsBuilder::default();
    // MARGIN_REPRODUCIBLE=1: build in RISC Zero's pinned Docker image, so that everyone gets
    // the same image ID.
    println!("cargo:rerun-if-env-changed=MARGIN_REPRODUCIBLE");
    if std::env::var("MARGIN_REPRODUCIBLE").as_deref() == Ok("1") {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().unwrap();
        options.use_docker(DockerOptionsBuilder::default().root_dir(root).build().unwrap());
    }
    embed_methods_with_options(HashMap::from([("margin-guest", options.build().unwrap())]));
}
