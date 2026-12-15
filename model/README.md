# Margin protocol model

A symbolic model of Margin's protocol as a strand space, on top of
[StrandsLean](https://github.com/matteobusi/strandslean), with machine-checked proofs of
its security properties. The design it models is `docs/protocol.md`.

## How to audit

Read two files, in this order. Nothing else needs reading.

1. **`MarginModel/Protocol.lean`: the model.** All definitions the properties depend on,
   with no proofs: data, interface trees and their hash, messages, the attacker and the
   honest roles, what Margin's image checks, what the verifier checks, and the
   conclusions. The five assumptions (A1–A5) are marked where they enter.
2. **`MarginModel/Properties.lean`: the properties.** Every property, its full statement
   and its named hypotheses. Each statement is checked against its proof: if it differed
   from what is proved, the file would not build.

Then check that the properties are not vacuous and depend on no extra axioms:

3. **`MarginModel/Sanity.lean`**: a hash function satisfying A2 exists; a concrete
   honest execution (owner, list signer, prover, verifier) satisfies every hypothesis of
   `verifier_sound`; and the guest refuses three final runs that would hide a
   statement's meaning (a module's own `Real.pi`, a definition opened only as a
   statement, a definition left out of the cone).
4. **`lake env lean Axioms.lean`**: each property depends only on `propext`,
   `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or
   `axiom` in the model.

`MarginModel/Proofs/` holds the proofs: Lean checks them, no reading needed.

## What is not modelled

Kernel soundness ("K accepts" is abstract: `Params.Accepts`); the environment's content
beyond which names it declares (`Params.envHas`); how the guest proves a name absent from
the sorted environment tree (its result is modelled, as the check `no_shadowing`); leaf
origins; `note`; `env_require`; list expiry; revocation; P3 as indistinguishability.

## What else is trusted

From StrandsLean (pinned in `lakefile.toml`), the definitions used in the statements:
`Node`, `SignedTerm` (`⊕`, `⊖`), `Node.unsTerm`, `Bundle`, `IsBundle`, `BundleInSS` and
`TermSig` (in `StrandsLean/Common/Strands.lean`, `Bundles.lean`,
`EmbeddedTraceStrands.lean`). Their lemmas are used only in proofs.

## Properties

| Property | Statement |
|---|---|
| `keys_secret` | the key of an uncompromised principal is never seen |
| `signatures_authentic` | a seen signature of an uncompromised principal was approved by it |
| `receipts_valid` (P1, P2, P4) | every seen receipt is valid: a run made it, its approvals are genuine, and its dependency receipts are valid |
| `receipt_tree_ok` | a seen receipt of Margin's image, whose `self` is that image, has a tree of runs where every run passed its checks, every listed kernel accepted every run, and every module of another owner is accounted for in `uses` and approved |
| `final_owner_approved` | the owner approved a public journal |
| `proofs_not_transmitted` | the proofs a prover keeps are never sent (weaker than P3: P3, indistinguishability, is not proved) |
| `public_entries_proof_free` | public theorem entries carry no proof |
| `openings_sound` | an audit path to the root proves the leaf is in the tree |
| `verifier_sound` | end to end: under A4, an accepted receipt gives a listed image and environment, a good tree for at least one kernel of every policy clause, the owner's approval, leaves that are exactly the final run's interface, and leaves that **fix the meaning of every statement** (`FixesMeaning`: every name they mention is a leaf or in the environment, none shadows the environment, every definition is shown in full) |

## Build

```
lake exe cache get   # Mathlib build cache
lake build
lake env lean Axioms.lean
```

Lean `v4.36.0`, Mathlib `v4.36.0`.
