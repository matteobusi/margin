//! nanoda_lib as a kernel of the core: `accepts` says whether nanoda accepts the module's
//! declarations, added after their context.
//!
//! CE does not hold all that nanoda reads: the recursors of a block, its counts, the types of
//! `Quot`. The prover gives them ([`Hint`]), and they are **not trusted**: nanoda derives them
//! itself and compares, when it checks the block or `Quot`. So `accepts` has nanoda check each
//! block and each `Quot`, those of the context too. The rest of the context is trusted (A6,
//! or an earlier run); its statement forms go to nanoda as axioms (K2).
//!
//! nanoda refuses by a panic, or by `exit(2)`; either way there is no receipt.
use margin_core::ce::{names, Decl, Name};
use margin_core::data::{Item, Own};
use margin_core::encode::{Digest, KernelId};
use nanoda_lib::util::Config;

mod records;
pub use records::{BlockHint, Hint, RecHint, RuleHint, TypeHint};

/// nanoda's configuration. It permits all axioms: the core checks them (`axioms_ok`). Its
/// extensions for `Nat` and `String` literals are those of Lean's kernel.
pub const CONFIG: &str = r#"{
    "use_stdin": true,
    "unsafe_permit_all_axioms": true,
    "unpermitted_axiom_hard_error": false,
    "nat_extension": true,
    "string_extension": true,
    "num_threads": 1,
    "print_success_message": false,
    "print_axioms": false
}"#;

const SOURCE: [u8; 20] = [
    0x7a, 0xa1, 0x7c, 0xf6, 0xd5, 0xac, 0xa6, 0xa2, 0x98, 0xdb, 0x93, 0x5f, 0x5a, 0x31, 0x70, 0x76,
    0xdb, 0x2d, 0x1e, 0x25,
];
/// `H_{ce1/kernel-patches}` and `H_{ce1/kernel-config}` (`docs/protocol.md`, "Kernel ID"):
/// `tests/id.rs` computes them.
const PATCHES: Digest = [
    222, 210, 120, 160, 13, 174, 32, 34, 133, 69, 119, 227, 224, 12, 52, 110, 199, 240, 15, 204, 40,
    47, 100, 246, 10, 120, 71, 254, 191, 191, 196, 162,
];
const CONFIG_HASH: Digest = [
    92, 218, 190, 26, 69, 75, 9, 179, 110, 103, 52, 104, 218, 207, 66, 110, 174, 236, 65, 136, 216,
    47, 63, 141, 14, 130, 0, 88, 81, 250, 141, 83,
];

/// The kernel ID of this adapter's nanoda.
pub fn id() -> KernelId {
    KernelId {
        name: b"nanoda_lib".to_vec(),
        version: b"0.4.33".to_vec(),
        source: SOURCE,
        patches: PATCHES,
        config: CONFIG_HASH,
    }
}

/// Whether nanoda accepts the declarations `own`, added in order after `context`. `hints` has
/// one hint for each block and each `Quot`, in order.
pub fn accepts(
    context: &[Item<Name, Decl>],
    own: &[Own<Name, Decl, Digest>],
    hints: &[Hint],
) -> Result<(), String> {
    let own_names: Vec<_> = own.iter().map(|d| names(&d.full)).collect();
    let mut out = records::Records::new(hints);
    // For each constant that nanoda gets: whether nanoda must check it.
    let mut check = Vec::new();
    for x in context {
        out.decl(&x.decl, &x.names)?;
        let derived = matches!(x.decl, Decl::Induct(..) | Decl::Quot);
        check.resize(check.len() + x.names.len(), derived);
    }
    for (d, names) in own.iter().zip(&own_names) {
        out.decl(&d.full, names)?;
        check.resize(check.len() + names.len(), true);
    }
    let config: Config = serde_json::from_str(CONFIG).map_err(|e| e.to_string())?;
    let (export, skipped) =
        nanoda_lib::parser::parse_export_records(out.finish()?, config).map_err(|e| e.to_string())?;
    if !skipped.is_empty() || export.declars.len() != check.len() {
        return Err("nanoda did not take every declaration".into());
    }
    for (d, check) in export.declars.values().zip(check) {
        if check {
            export.check_declar(d);
        }
    }
    Ok(())
}
