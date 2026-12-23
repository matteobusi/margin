# Receipts of real developments

Each was made with `margin prove` and an NVIDIA RTX 4090, over Lean 4.36.0's `Init`. The key is a throwaway test key,
so they do not show who made them. The sources are public here, so that you can compare.

| Directory | Theorem | Cycles | Proof |
|---|---|---|---|
| `soundness` | `MarginModel.Abstract.Refinement.soundness`: [Margin's own soundness](../../model/MarginModel/Abstract/Properties.lean), for any refinement of its model | 2,545 million | 81 minutes |
| `simple-auth` | `StrandsLean.Original.SimpleAuth.injective_agreement`, of [StrandsLean](https://github.com/matteobusi/strandslean): agreement in an authentication protocol | 2,420 million | 76 minutes |

Check one with `margin verify DIR`, read it as usual Lean with `margin show DIR`, or check it [in the browser](https://lean-margin.dev/#/examples). They were made before Mathlib was an environment, so what they use from
Mathlib is shown as the owner's (†), like what they use from StrandsLean: so the lists are long.
