**Research preview.** Show that a Lean kernel accepts your theorem, without showing its proof.

In your Lake project (Lean 4.35.0, 4.36.0 or 4.37.0-rc1; Linux on x86-64; the proof needs an NVIDIA GPU with 24 GB):

```sh
curl -fsSL https://lean-margin.dev/prove.sh | bash -s -- MODULE THEOREM
```

- This version is new code, built on a machine-checked model. It replaces versions 0.0.1 to 0.0.9:
  **do not rely on receipts of those versions**, which have known flaws.
- No external expert has audited it. Do not use it for claims that matter.
- The formats will change: no receipt made now stays valid.
- One kernel (nanoda), and Lean's `Init` as the only environment. What a theorem uses from Mathlib is
  proved again, and shown as if it were yours.

Check a receipt: <https://lean-margin.dev/#/verify>, or `margin verify DIR`. What you trust:
[`docs/security.md`](https://github.com/matteobusi/margin/blob/main/docs/security.md).
