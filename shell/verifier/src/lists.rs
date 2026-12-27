//! The trust lists and the verifier's configuration (`docs/trust-lists-v2.md`), as the core
//! reads them. The JSON is read strictly: a field that is unknown, missing or repeated, or a
//! value that is not in its one form, refuses the file.
use margin_core::ce::allowed_axioms;
use margin_core::data::{EnvEntry, ImageEntry, Pair, Status, TrustLists};
use margin_core::encode::{self, Digest, KernelId};
use margin_core::real::name_hash;
use margin_run::keys::{key_hash, signed, Signature};
use serde::{de::DeserializeOwned, Deserialize};
use serde_json::Value;

pub type Lists = TrustLists<Digest, KernelId>;
pub type Policy = margin_core::data::Policy<Digest, KernelId>;

/// The version of the formats that this verifier implements: `ce1`.
const CE1: u32 = 1;

type Error = String;

fn parse<T: DeserializeOwned>(what: &str, bytes: &[u8]) -> Result<T, Error> {
    serde_json::from_slice(bytes).map_err(|e| format!("{what}: {e}"))
}

fn hex_bytes(s: &str) -> Result<Vec<u8>, Error> {
    let digit = |c: u8| match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        _ => Err(format!("not lowercase hexadecimal: {s}")),
    };
    if !s.len().is_multiple_of(2) {
        return Err(format!("half a byte: {s}"));
    }
    s.as_bytes().chunks(2).map(|c| Ok(digit(c[0])? * 16 + digit(c[1])?)).collect()
}

fn hex<const N: usize>(s: &str) -> Result<[u8; N], Error> {
    hex_bytes(s)?.try_into().map_err(|_| format!("not {N} bytes: {s}"))
}

/// Seconds since 1970 of an instant `2027-03-14T00:00:00Z`.
fn instant(s: &str) -> Result<u64, Error> {
    let bad = || format!("not an instant: {s}");
    let form = b"0000-00-00T00:00:00Z";
    let b = s.as_bytes();
    let fits = |(c, f): (&u8, &u8)| if *f == b'0' { c.is_ascii_digit() } else { c == f };
    if b.len() != form.len() || !b.iter().zip(form).all(fits) {
        return Err(bad());
    }
    let n = |i: usize, k: usize| s[i..i + k].parse::<u64>().unwrap();
    let (y, m, d) = (n(0, 4), n(5, 2), n(8, 2));
    let (hour, min, sec) = (n(11, 2), n(14, 2), n(17, 2));
    let leap = |y: u64| y.is_multiple_of(4) && (!y.is_multiple_of(100) || y.is_multiple_of(400));
    let days = |y: u64, m: u64| match m {
        2 => 28 + u64::from(leap(y)),
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    };
    if y < 1970 || !(1..=12).contains(&m) || !(1..=days(y, m)).contains(&d) || hour > 23 || min > 59 || sec > 59 {
        return Err(bad());
    }
    let day = (1970..y).map(|y| 365 + u64::from(leap(y))).sum::<u64>() + (1..m).map(|m| days(y, m)).sum::<u64>() + d - 1;
    Ok(((day * 24 + hour) * 60 + min) * 60 + sec)
}

fn number(n: u64) -> Result<u64, Error> {
    if n < 1 << 53 { Ok(n) } else { Err(format!("{n} is too large")) }
}

fn format_is_2(n: u32) -> Result<(), Error> {
    if n == 2 { Ok(()) } else { Err(format!("list format {n}")) }
}

fn format_version(s: &str) -> Result<u32, Error> {
    if s == "ce1" { Ok(CE1) } else { Err(format!("format version {s}")) }
}

fn status(s: &str) -> Result<Status, Error> {
    match s {
        "accepted" => Ok(Status::Accepted),
        "superseded" => Ok(Status::Superseded),
        "revoked" => Ok(Status::Revoked),
        _ => Err(format!("status {s}")),
    }
}

/// `name@version/source/patches/config`; or `lean4@commit`, Lean's own kernel on the export.
fn checker_id(s: &str) -> Result<KernelId, Error> {
    let (name, rest) = s.split_once('@').ok_or_else(|| format!("not a kernel ID: {s}"))?;
    let parts: Vec<&str> = rest.split('/').collect();
    let (version, source, patches, config) = match (name, &parts[..]) {
        ("lean4", [commit]) => ("", hex(commit)?, [0; 32], [0; 32]),
        ("lean4", _) => return Err(format!("not a kernel: {s}")),
        (_, [version, source, patches, config]) => (*version, hex(source)?, hex(patches)?, hex(config)?),
        _ => return Err(format!("not a kernel ID: {s}")),
    };
    Ok(KernelId { name: name.into(), version: version.into(), source, patches, config })
}

fn clauses(l: &[Vec<String>]) -> Result<Vec<Vec<KernelId>>, Error> {
    l.iter().map(|c| c.iter().map(|k| checker_id(k)).collect()).collect()
}

// The files. A field of type `Value` is build data: shown to people, or used to build again.

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ManifestJson {
    format: u32,
    sequence: u64,
    not_after: String,
    checkers: String,
    envs: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SignatureJson {
    format: u32,
    pk: String,
    sig: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PolicyJson {
    require: Vec<Vec<String>>,
    env_require: Vec<Vec<String>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CheckersJson {
    format: u32,
    default_policy: PolicyJson,
    checkers: Vec<CheckerJson>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EnvsJson {
    format: u32,
    envs: Vec<EnvJson>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct KernelJson {
    name: String,
    version: String,
    source: String,
    patches: String,
    config: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AxiomsJson {
    allowed: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Risc0Json {
    #[serde(rename = "version")]
    _version: String,
    control_root: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CheckerJson {
    image_id: String,
    format_version: String,
    status: String,
    status_reason: String,
    since: String,
    #[serde(rename = "margin")]
    _margin: Value,
    kernels: Vec<KernelJson>,
    axioms: AxiomsJson,
    #[serde(rename = "guest_lock")]
    _guest_lock: String,
    risc0: Risc0Json,
    #[serde(rename = "toolchain")]
    _toolchain: Value,
    #[serde(rename = "verification")]
    _verification: Value,
    #[serde(rename = "rebuild")]
    _rebuild: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EnvJson {
    env_root: String,
    format_version: String,
    status: String,
    lean: LeanJson,
    #[serde(rename = "exporter")]
    _exporter: Value,
    #[serde(rename = "envbuild")]
    _envbuild: Value,
    packages: Vec<PackageJson>,
    #[serde(rename = "lake_manifest")]
    _lake_manifest: Value,
    checked_by: Vec<String>,
    rebuild: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LeanJson {
    version: String,
    githash: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PackageJson {
    name: String,
    url: String,
    rev: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PinnedJson {
    format: u32,
    checkers: Vec<CheckerJson>,
    envs: Vec<EnvJson>,
    pairs: Vec<[String; 2]>,
}

/// The verifier's own configuration.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ConfigJson {
    format: u32,
    /// The list key; `null`: use no signed lists.
    list_key: Option<String>,
    min_sequence: u64,
    require: Vec<Vec<String>>,
    env_require: Vec<Vec<String>>,
}

struct Sha;
impl margin_core::real::Outside for Sha {
    fn sha256(x: &[u8]) -> Digest {
        margin_run::sha256(x)
    }
    fn kernel_accepts(
        _: &KernelId,
        _: &[crate::Leaf],
        _: &[margin_core::data::Own<margin_core::ce::Name, margin_core::ce::Decl, Digest>],
    ) -> bool {
        false
    }
    fn receipt(&self, _: &Digest, _: &[u8]) -> bool {
        false
    }
    fn signed(&self, _: &Digest, _: &[u8]) -> bool {
        false
    }
    fn lists_signed(&self, _: &Digest, _: &Lists) -> bool {
        false
    }
}

/// What the core does not read of the entries.
#[derive(Default)]
pub struct Extra {
    /// The control root that the entry of each image names.
    pub control_roots: Vec<(Digest, Digest)>,
    /// The images that an entry revokes, and why: for the message to a reader.
    pub revoked: Vec<(Digest, String)>,
    /// What each environment is, in words.
    pub envs: Vec<(Digest, String)>,
}

fn image_entry(c: &CheckerJson, extra: &mut Extra) -> Result<ImageEntry<Digest, KernelId>, Error> {
    instant(&c.since)?;
    let kernels = c.kernels.iter().map(|k| {
        checker_id(&format!("{}@{}/{}/{}/{}", k.name, k.version, k.source, k.patches, k.config))
    });
    // The core compares hashes, in the order of `allowed_axioms`. The file's order is fixed too.
    let allowed = c.axioms.allowed == ["Classical.choice", "Quot.sound", "propext"];
    let axioms = if allowed { allowed_axioms().iter().map(name_hash::<Sha>).collect() } else { vec![] };
    let image = hex(&c.image_id)?;
    extra.control_roots.push((image, hex(&c.risc0.control_root)?));
    let status = status(&c.status)?;
    if matches!(status, Status::Revoked) {
        extra.revoked.push((image, c.status_reason.clone()));
    }
    Ok(ImageEntry {
        image,
        kernels: kernels.collect::<Result<_, _>>()?,
        format: format_version(&c.format_version)?,
        axioms,
        status,
    })
}

fn env_entry(e: &EnvJson, extra: &mut Extra) -> Result<EnvEntry<Digest, KernelId>, Error> {
    let root = hex(&e.env_root)?;
    hex::<20>(&e.lean.githash)?;
    let mut words = format!("Lean {:?} ({})", e.lean.version, e.lean.githash);
    for p in &e.packages {
        hex::<20>(&p.rev)?;
        words += &format!("\n  package {:?}, {:?} at {}", p.name, p.url, p.rev);
    }
    words += &format!("\n  made by: {:?}", e.rebuild);
    extra.envs.push((root, words));
    Ok(EnvEntry {
        root,
        format: format_version(&e.format_version)?,
        checked_by: e.checked_by.iter().map(|k| checker_id(k)).collect::<Result<_, _>>()?,
        status: status(&e.status)?,
    })
}

/// The bytes of the four files of the signed lists.
pub struct ListFiles {
    pub manifest: Vec<u8>,
    pub signature: Vec<u8>,
    pub checkers: Vec<u8>,
    pub envs: Vec<u8>,
}

/// Lists, with the hash of the key that signed the files they were read from.
pub struct SignedLists {
    pub lists: Lists,
    pub signer: Digest,
}

/// Read the lists. An error if the files do not belong together, or no key signed them.
pub fn read_lists(f: &ListFiles, extra: &mut Extra) -> Result<SignedLists, Error> {
    let s: SignatureJson = parse("manifest.sig.json", &f.signature)?;
    format_is_2(s.format)?;
    let s = Signature { public_key: hex_bytes(&s.pk)?, signature: hex_bytes(&s.sig)? };
    let signer = key_hash(&s.public_key);
    let mut message = Vec::new();
    encode::bytes(b"margin/lists/v2", &mut message);
    encode::digest(&margin_run::sha256(&f.manifest), &mut message);
    if !signed(&signer, &message, &s) {
        return Err("the signature of the lists does not verify".into());
    }
    Ok(SignedLists { lists: read_unsigned(f, extra)?, signer })
}

/// What the files say, whoever signed them: for the tool that makes them.
pub fn read_unsigned(f: &ListFiles, extra: &mut Extra) -> Result<Lists, Error> {
    let m: ManifestJson = parse("manifest.json", &f.manifest)?;
    format_is_2(m.format)?;
    if hex(&m.checkers)? != margin_run::sha256(&f.checkers) || hex(&m.envs)? != margin_run::sha256(&f.envs) {
        return Err("a list is not the one that the manifest names".into());
    }
    let c: CheckersJson = parse("checkers.json", &f.checkers)?;
    format_is_2(c.format)?;
    clauses(&c.default_policy.require)?;
    clauses(&c.default_policy.env_require)?;
    let e: EnvsJson = parse("envs.json", &f.envs)?;
    format_is_2(e.format)?;
    Ok(TrustLists {
        sequence: number(m.sequence)?,
        not_after: instant(&m.not_after)?,
        images: c.checkers.iter().map(|c| image_entry(c, extra)).collect::<Result<_, _>>()?,
        envs: e.envs.iter().map(|e| env_entry(e, extra)).collect::<Result<_, _>>()?,
    })
}

/// Read the configuration, and the pinned entries, if there are some.
pub fn read_policy(config: &[u8], pinned: Option<&[u8]>, extra: &mut Extra) -> Result<Policy, Error> {
    let c: ConfigJson = parse("the configuration", config)?;
    format_is_2(c.format)?;
    let list_key = c.list_key.as_deref().map(hex_bytes).transpose()?;
    let mut policy = Policy {
        list_key: list_key.as_ref().map_or([0; 32], |k| key_hash(k)),
        use_lists: list_key.is_some(),
        pinned_images: vec![],
        pinned_envs: vec![],
        pairs: vec![],
        min_sequence: number(c.min_sequence)?,
        require: clauses(&c.require)?,
        env_require: clauses(&c.env_require)?,
        format: CE1,
    };
    if let Some(p) = pinned {
        let p: PinnedJson = parse("the pinned entries", p)?;
        format_is_2(p.format)?;
        policy.pinned_images = p.checkers.iter().map(|c| image_entry(c, extra)).collect::<Result<_, _>>()?;
        policy.pinned_envs = p.envs.iter().map(|e| env_entry(e, extra)).collect::<Result<_, _>>()?;
        for [image, env] in &p.pairs {
            policy.pairs.push(Pair { image: hex(image)?, env: hex(env)? });
        }
    }
    Ok(policy)
}

#[test]
fn instants() {
    assert_eq!(instant("1970-01-01T00:00:00Z"), Ok(0));
    assert_eq!(instant("2027-03-14T00:00:01Z"), Ok(1_804_982_401));
    assert_eq!(instant("2028-02-29T23:59:59Z"), Ok(1_835_481_599));
    for bad in ["2027-02-29T00:00:00Z", "2027-03-14T00:00:00", "2027-03-14 00:00:00Z", "2027-13-01T00:00:00Z", "+027-03-14T00:00:00Z"] {
        assert!(instant(bad).is_err(), "{bad}");
    }
}
