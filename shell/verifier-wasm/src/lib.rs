//! `check_release` for the website (`../../web`).
use wasm_bindgen::prelude::*;

/// What the receipt shows (`Accepted`, as JSON); an exception if it is refused.
#[wasm_bindgen]
pub fn check(receipt: &[u8], published: &[u8]) -> Result<String, JsError> {
    let accepted = margin_verifier::check::check_release(receipt, published).map_err(|e| JsError::new(&e))?;
    Ok(serde_json::to_string(&accepted)?)
}
