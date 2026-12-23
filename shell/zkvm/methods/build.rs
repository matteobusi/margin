use risc0_build::{embed_methods_with_options, DockerOptionsBuilder, GuestOptionsBuilder};
use std::collections::HashMap;
use std::path::{Path, PathBuf};

fn main() {
    // MARGIN_PREBUILT=<directory with margin-guest.bin and margin-tiny.bin>: use guests that are
    // built already, so that every machine has the same image ID.
    println!("cargo:rerun-if-env-changed=MARGIN_PREBUILT");
    if let Ok(dir) = std::env::var("MARGIN_PREBUILT") {
        return prebuilt(&PathBuf::from(dir));
    }
    // MARGIN_REPRODUCIBLE=1: build in RISC Zero's pinned Docker image, so that everyone gets
    // the same image ID.
    println!("cargo:rerun-if-env-changed=MARGIN_REPRODUCIBLE");
    let options = || {
        let mut options = GuestOptionsBuilder::default();
        if std::env::var("MARGIN_REPRODUCIBLE").as_deref() == Ok("1") {
            let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().unwrap();
            let tag = include_str!("docker-tag").trim().to_string();
            options.use_docker(DockerOptionsBuilder::default().root_dir(root).docker_container_tag(tag).build().unwrap());
        }
        options.build().unwrap()
    };
    embed_methods_with_options(HashMap::from([("margin-guest", options()), ("margin-tiny", options())]));
}

fn prebuilt(dir: &Path) {
    let mut out = String::new();
    for (file, name) in [("margin-guest.bin", "MARGIN_GUEST"), ("margin-tiny.bin", "MARGIN_TINY")] {
        let path = dir.join(file).canonicalize().unwrap();
        println!("cargo:rerun-if-changed={}", path.display());
        let id = risc0_binfmt::compute_image_id(&std::fs::read(&path).unwrap()).unwrap();
        out += &format!("pub const {name}_ELF: &[u8] = include_bytes!({path:?});\n");
        out += &format!("pub const {name}_ID: [u32; 8] = {:?};\n", id.as_words());
    }
    std::fs::write(Path::new(&std::env::var("OUT_DIR").unwrap()).join("methods.rs"), out).unwrap();
}
