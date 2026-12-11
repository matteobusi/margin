//! Canonical declaration encoding (CE): the strict decoder accepts only what the encoder
//! produces; the trusted decoder never panics and what it decodes re-encodes canonically.
#![no_main]
use libfuzzer_sys::fuzz_target;
use margin_canon::{decode_decl, decode_decl_trusted, encode_decl, Arena};

fuzz_target!(|data: &[u8]| {
    let mut arena = Arena::new();
    if let Ok(d) = decode_decl(data, &mut arena) {
        assert_eq!(encode_decl(&arena, &d), data);
    }
    let mut arena = Arena::new();
    if let Ok(d) = decode_decl_trusted(data, &mut arena) {
        let bytes = encode_decl(&arena, &d);
        let mut fresh = Arena::new();
        let d2 = decode_decl(&bytes, &mut fresh).expect("encoder output is canonical");
        assert_eq!(encode_decl(&fresh, &d2), bytes);
        let _ = d.key();
        let _ = d.defined_names();
    }
});
