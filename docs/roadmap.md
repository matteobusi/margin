# Roadmap

State: 2026-12-24. The plan that led here is in [`legacy/roadmap.md`](legacy/roadmap.md).

## Done

- The protocol's model in Lean, with an attacker, and its proofs.
- The core in Rust, proved to follow the model; the code around it, tested.
- Receipts over all of Lean's `Init`, and over Mathlib ([examples](../shell/examples/README.md)).
- Mathlib v4.35.0, v4.36.0 and v4.37 as environments: a reader sees its definitions as Mathlib's, and its lemmas are not proved again.
- One receipt for several theorems, and `margin show`, which writes a receipt as usual in Lean.
- Signed lists, and how to do without them (`margin-lists`).
- One command for a Lake project (`margin prove`, `prove.sh`), and a verifier in the browser.

## Before a first stable release (0.1.0)

1. **An outside reader** of the adapter to nanoda (`shell/nanoda/src/`), the most critical code that is
   not proved.
2. **Real developments**: receipts of them, with their cost.
3. **No code of ours in the assumptions** ([the rule](../core/README.md#the-rule-our-code-is-not-in-the-assumptions)): first the
   adapter to nanoda. Then lower the cost of a proof.
4. **Frozen formats** (CE and the files), with a version, so that receipts stay valid.
5. **Signed lists** by the release key, and the handover from the old key.

## After

- **More Lean versions.** Each needs an entry for its `Init`, from `margin-lists env`.
- **Lean 4.38** adds literals of byte arrays to the kernel's language: it needs a nanoda that has them, and then a
  new format of terms.
- **More pairs of Lean and Mathlib**, each built also from source: the entries now are of Mathlib's compiled files.
  An entry takes about 70 minutes and 14 GB of memory from these files, and hours more from source. A build runs code
  of the packages, so it wants a sandbox.
- **Easier to read**: the names of bound variables (which the owner says, and nothing checks), usual notation on the
  website, and one file for a receipt.
- **A second kernel**, con-ron, which has a proof ([`kernels.md`](kernels.md)).
- **An external audit.** Margin should not carry claims that matter before it.
- Modules that use other owners' modules, from the command line.
- Other systems than Linux on x86-64; less expensive proofs.
