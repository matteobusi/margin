//! Journals: the verifier decodes them. Decoding never panics, and a decoded journal
//! re-encodes to the same bytes (one journal, one byte string).
#![no_main]
use libfuzzer_sys::fuzz_target;
use margin_journal::{Journal, ModJournal};

fuzz_target!(|data: &[u8]| {
    if let Ok(j) = Journal::decode(data) {
        assert_eq!(j.encode(), data, "journal encoding is not canonical");
    }
    if let Ok(j) = ModJournal::decode(data) {
        assert_eq!(j.encode(), data, "module journal encoding is not canonical");
    }
});
