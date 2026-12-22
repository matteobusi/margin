//! The hashes in the kernel ID (`docs/protocol.md`, "Kernel ID").
use margin_core::ce::{builtin_names, Name};
use margin_core::encode;
use sha2::{Digest, Sha256};

fn text(n: &Name) -> String {
    match n {
        Name::Str(p, s) => match &**p {
            Name::Anonymous => String::from_utf8(s.clone()).unwrap(),
            p => format!("{}.{}", text(p), std::str::from_utf8(s).unwrap()),
        },
        _ => panic!("a built-in name is text"),
    }
}

#[test]
fn kernel_id() {
    let id = margin_nanoda::id();

    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../third_party/nanoda-patches");
    let mut patches: Vec<_> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).collect();
    patches.sort();
    let mut x = Vec::new();
    encode::bytes(b"ce1/kernel-patches", &mut x);
    encode::uvar(patches.len() as u64, &mut x);
    for p in patches {
        encode::bytes(p.file_name().unwrap().to_str().unwrap().as_bytes(), &mut x);
        encode::bytes(&std::fs::read(p).unwrap(), &mut x);
    }
    assert_eq!(id.patches[..], Sha256::digest(&x)[..], "patches: {:?}", Sha256::digest(&x));

    let mut names: Vec<_> = builtin_names().iter().map(text).collect();
    names.sort();
    let mut x = Vec::new();
    encode::bytes(b"ce1/kernel-config", &mut x);
    encode::bytes(margin_nanoda::CONFIG.as_bytes(), &mut x);
    encode::uvar(names.len() as u64, &mut x);
    for n in names {
        encode::bytes(n.as_bytes(), &mut x);
    }
    assert_eq!(id.config[..], Sha256::digest(&x)[..], "config: {:?}", Sha256::digest(&x));
}
