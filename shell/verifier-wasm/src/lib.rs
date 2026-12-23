//! `check_release` for the website (`../../web`).
use wasm_bindgen::prelude::*;

/// What the receipt shows, in words; an exception if it is refused.
#[wasm_bindgen]
pub fn check(receipt: &[u8], published: &[u8]) -> Result<String, JsError> {
    margin_verifier::check::check_release(receipt, published).map_err(|e| JsError::new(&e))
}
