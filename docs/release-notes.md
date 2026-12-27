**Research preview.** Show that a Lean kernel accepts your theorem, without showing its proof.

In your Lake project (Lean 4.35.0, 4.36.0, 4.37.0 or 4.37.1; Linux on x86-64; the proof needs an NVIDIA GPU with 24 GB):

```sh
curl -fsSL https://lean-margin.dev/prove.sh | bash -s -- MODULE THEOREM
```

- This version is new code, built on a machine-checked model. It replaces versions 0.0.1 to 0.0.9:
  **do not rely on receipts of those versions**, which have known flaws.
- **Receipts of preview.1 to preview.3 are no longer accepted: make them again, and do not check receipts with those
  versions.** Their RISC Zero, 3.1.0, had [flaws](https://github.com/risc0/risc0/security/advisories/GHSA-2hwm-f3w3-mqh4)
  with which a dishonest prover can make a receipt for a false statement. This version uses RISC Zero 3.2.0.
- No external expert has audited it. Do not use it for claims that matter.
- The formats will change: no receipt made now stays valid.
- One kernel (nanoda). A receipt is over Lean's `Init`, or over Mathlib v4.35.0, v4.36.0, v4.37.0 or v4.37.1. With another
  Mathlib, what a theorem uses from it is proved again, and shown as if it were yours.
- The Mathlib entries are of the compiled files of Mathlib's servers. Lean's kernel checked all their proofs again; a
  build from source, which would confirm the definitions, is still to do.
- A receipt is one file, `receipt.margin`. The website shows its statements in Lean's usual notation.
- One receipt can show several theorems, or all those of a module: `MODULE --all`.

Check a receipt: <https://lean-margin.dev/#/verify>, or `margin verify receipt.margin`. `margin show receipt.margin` writes it as usual in Lean, with your own
Lean. What you trust:
[`docs/security.md`](https://github.com/matteobusi/margin/blob/main/docs/security.md).
