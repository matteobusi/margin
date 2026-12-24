# Receipts of real developments

Each was made with `margin prove` and a rented NVIDIA RTX 4090. The keys are throwaway test keys,
so they do not show who made them. The sources are public here, so that you can compare.

| Receipt | Theorem | Over | Cycles | Proof |
|---|---|---|---|---|
| `irrational-power.margin` | [`irrational_rpow_rational`](irrational-power/Powers.lean): an irrational number to an irrational power can be rational | Mathlib v4.36.0 | 928 million | 21 minutes |
| `soundness.margin` | `MarginModel.Abstract.Refinement.soundness`: [Margin's own soundness](../../model/MarginModel/Abstract/Properties.lean), for any refinement of its model | Mathlib v4.36.0 | 2,076 million | 51 minutes |
| `simple-auth.margin` | `StrandsLean.Original.SimpleAuth.injective_agreement`, of [StrandsLean](https://github.com/matteobusi/strandslean): agreement in an authentication protocol | `Init` of Lean 4.36.0 | 2,420 million | 76 minutes |

Check one with `margin verify FILE.margin`, or [in the browser](https://lean-margin.dev/#/examples). `margin show FILE.margin` writes it as usual
in Lean; over Mathlib, add `--project` and a project with that Mathlib, such as `irrational-power` after `lake exe cache get`:

```text
theorem irrational_rpow_rational†1 :
    ∃ x0 x1, Irrational x0 ∧ Irrational x1 ∧ ¬Irrational (x0 ^ x1)
```

`simple-auth.margin` is over `Init`: what it uses from Mathlib is shown as the owner's (†).
