//! Margin's core: the code that decides.
//!
//! * [`guest::check`]: may the guest commit this journal?
//! * [`verifier::verify`]: may a verifier accept this receipt?
//!
//! Both only *check*. The prover proposes everything, the journal included; nothing here
//! computes a result that must be trusted. Aeneas translates this crate to Lean
//! (`lean/MarginCore/Extracted.lean`), and `lean/MarginCore/Refinement.lean` proves that the
//! two functions refine the protocol model, so that its guarantees P1-P8 hold for them.
//!
//! What the core needs from outside is one trait, [`Host`]. The proof's assumptions about
//! it are two Lean structures, `Correct` and `Says` (`lean/MarginCore/Host.lean`).
//!
//! Style: safe Rust in the subset Aeneas translates; one function for each check, with
//! the check's name in `docs/protocol.md`; no `unsafe`, no dependency.
#![no_std]
#![forbid(unsafe_code)]
extern crate alloc;

pub mod ce;
pub mod data;
pub mod encode;
pub mod guest;
pub mod host;
pub mod list;
pub mod real;
pub mod table;
pub mod tree;
pub mod verifier;
