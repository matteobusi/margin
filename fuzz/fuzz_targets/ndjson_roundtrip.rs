//! The lean4export writer that feeds nanoda in the guest: for any declaration the CE
//! decoder accepts, writing it as lean4export and reading it back gives the same
//! declaration (or the writer refuses it).
#![no_main]
use libfuzzer_sys::fuzz_target;
use margin_canon::lean4export::{read_ndjson, write_ndjson};
use margin_canon::{decode_decl_trusted, encode_decl, Arena};

fuzz_target!(|data: &[u8]| {
    let mut arena = Arena::new();
    let Ok(d) = decode_decl_trusted(data, &mut arena) else { return };
    let Ok(text) = write_ndjson(&arena, &[&d]) else { return };
    let mut back = Arena::new();
    let decls = read_ndjson(&text, &mut back).expect("reader accepts writer output");
    assert_eq!(decls.len(), 1);
    assert_eq!(encode_decl(&back, &decls[0]), encode_decl(&arena, &d), "lean4export round trip changed the declaration");
});
