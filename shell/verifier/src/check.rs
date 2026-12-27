//! From the bytes of a receipt to what a reader sees: for `margin-verify`, `margin verify` and the
//! website.
use crate::lists::{read_policy, Extra, Policy, SignedLists};
use crate::{file, show, verify, Published};
use margin_run::Jr;

/// What this release accepts without signed lists: its guest, over the environments that
/// `margin-lists pin` computed (`docs/trust-lists-v2.md`, "Pinning and recheck").
pub const CONFIG: &[u8] = include_bytes!("../release/config.json");
pub const PINNED: &[u8] = include_bytes!("../release/pinned.json");

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

/// Seconds since 1970.
pub fn now() -> Result<u64, String> {
    let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    t.map(|t| t.as_secs()).map_err(|e| e.to_string())
}

fn report(j: &Jr, extra: &Extra) -> String {
    let env = extra.envs.iter().find(|(r, _)| *r == j.env).map_or("", |(_, words)| words);
    let mut out = format!("image: {}\nenvironment: {env}\n  root {}\n", hex(&j.self_id), hex(&j.env));
    for k in &j.kernels {
        out += &format!("kernel: {} {} ({})\n", show::text(&k.name), show::text(&k.version), hex(&k.source));
    }
    out += &format!("owner (key hash): {}\n", hex(&j.owner));
    for u in &j.uses {
        out += &format!("uses: \"{}\" by {}\n", show::text(&u.module), hex(&u.owner));
    }
    out += &format!("the owner says: module \"{}\", note \"{}\"\n", show::text(&j.module), show::text(&j.note));
    out
}

/// What an accepted receipt shows.
#[derive(serde::Serialize)]
pub struct Accepted {
    /// The image, the environment, the kernels, and the owner.
    pub report: String,
    #[serde(flatten)]
    pub shown: show::Shown,
}

const LEGEND: &str = "Names with † are the owner's: compare their numbers, as names can look alike. All others are the environment's.
x0, x1, … are bound variables. s1, s2, … are repeated parts of a term, written once below it.";

impl Accepted {
    /// In words; `full`: also the declarations that cannot change what the others say.
    pub fn words(&self, full: bool) -> String {
        format!("{}\n{LEGEND}\n\n{}", self.report, self.shown.words(full))
    }
}

/// Whether to accept the receipt, a file of `file::join`; if so, what it shows.
pub fn check(
    policy: &Policy,
    lists: Option<&SignedLists>,
    extra: &Extra,
    now: u64,
    file: &[u8],
) -> Result<Accepted, String> {
    let (receipt, published) = file::split(file)?;
    let receipt = bincode::deserialize(receipt).map_err(|e| format!("the receipt: {e}"))?;
    let published: Published = postcard::from_bytes(published).map_err(|e| format!("the leaves: {e}"))?;
    verify(policy, lists, extra, now, &receipt, &published).map_err(|e| {
        match extra.revoked.iter().find(|(i, _)| *i == published.journal.self_id) {
            Some((_, why)) => format!("{e}: the program that made this receipt is revoked. {why}"),
            None => e,
        }
    })?;
    Ok(Accepted { report: report(&published.journal, extra), shown: show::shown(&published.leaves) })
}

/// `check`, with the entries of this release. They do not expire, so the time is not read.
pub fn check_release(file: &[u8]) -> Result<Accepted, String> {
    let mut extra = Extra::default();
    let policy = read_policy(CONFIG, Some(PINNED), &mut extra)?;
    check(&policy, None, &extra, 0, file)
}
