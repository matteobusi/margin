# Margin protocol model

A symbolic model of Margin's protocol (`docs/protocol.md`) as a strand space, on top of
[StrandsLean](https://github.com/matteobusi/strandslean), with machine-checked proofs.

## How to audit

1. **`MarginModel/Protocol.lean`**: every definition, no proofs. Its header explains how
   the parts connect; assumptions A1–A8 are marked where they enter.
2. **`MarginModel/Properties.lean`**: every property, with its complete statement. If a
   statement differed from what is proved, the file would not build.
3. **`MarginModel/Sanity.lean`** and the files it lists: an honest execution that
   satisfies every hypothesis, and an attack for each check the properties need.
4. **`lake env lean Axioms.lean`**: everything depends only on `propext`,
   `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or `axiom`.

`MarginModel/Proofs/` needs no reading: Lean checks it.

## Properties

| Property | Statement |
|---|---|
| `keys_secret` | the key of an uncompromised principal is never seen |
| `signatures_authentic` | a seen signature of an uncompromised principal was approved by it |
| `receipts_valid` (P1, P2, P4) | every seen receipt is valid: a run made it, its approvals are genuine, its dependency receipts are valid |
| `proofs_not_transmitted` | the proofs a prover keeps are never sent (weaker than P3, indistinguishability, which is not proved) |
| `public_entries_proof_free` | public entries carry no proof |
| `openings_sound` | an audit path to the root proves the leaf is in the tree |
| `verifier_sound` | under A4, an accepted receipt gives `Accepted`: a listed image and environment; the approvals of the owner and of every other owner whose modules were used; a good tree of runs for every kernel the journal lists; leaves that are exactly the final interface; and, under A6, leaves that mean what the kernels checked |
| `published_true` | for any semantics of statements in which meaning is local (A8): under A4, A6, A7 and correct environments, every published leaf holds, read as a reader reads it |
| `…_needed_only` | the two above, for an image and a verifier that skip the checks not needed |

## What each check is for

Each check is one constructor of `Check` (the image) or `VCheck` (the verifier).

| Check | Without it | Attack |
|---|---|---|
| `envOpened` | the kernels get a declaration the environment does not have | `envOpened_needed` |
| `depsSameImage` | a dependency of the attacker's image is used, one level down | `depsSameImage_needed` |
| `depsSameEnv` | a dependency checked over a bad environment is used | `depsSameEnv_needed` |
| `depReceipts` | a made-up dependency is used | `depReceipts_needed` |
| `openedOnRoot` | a declaration of no dependency is opened | `openedOnRoot_needed` |
| `openedClosed` | a dependency's theorem is read with another dependency's `x`, or with the environment's `Real.pi` where the dependency had its own | `openedClosed_needed`, `envTags_needed` |
| `kernelsAccept` | an unchecked `False` is published | `kernelsAccept_needed` |
| `axiomsOK` | a `False` proved with `sorryAx` is published | `axiomsOK_needed` |
| `ifaceInPool` | the interface holds a `False` the run never declared | `ifaceInPool_needed` |
| `coneClosed` | a definition a statement mentions is not shown | `coneClosed_needed` |
| `noShadowing` | a module's own `Real.pi` reads as the environment's | `noShadowing_needed` |
| `kernelsNonempty` | no kernel checked anything (needs a verifier with an empty policy) | `kernelsNonempty_needed` |
| `depApprovals` | a module of another owner is used without approval | `depApprovals_needed` |
| `finalApproval` | a final receipt names an owner who never approved it | `finalApproval_needed` |
| verifier `signed` | an untrusted signer's lists accept the attacker's image | `signed_needed` |
| verifier `imageListed` | the attacker's image is accepted (needs an empty policy) | `imageListed_needed` |
| verifier `isPublic` | a module receipt is accepted as a result | `isPublic_needed` |
| verifier `selfId` | a final run that required the attacker's image of its dependencies is accepted | `selfId_needed` |
| verifier `envListed` | a run over a bad environment is accepted | `envListed_needed` |
| verifier `allLeaves`, `distinct` | a definition a statement mentions is not shown | `allLeaves_needed`, `distinct_needed` |
| verifier `onRoot` | a leaf the interface does not have is shown | `onRoot_needed` |
| verifier `policy` | restated in the conclusion (`Accepted.policy`) | — |
| assumption A6 | with every check, a private `Real.pi` changes what the environment's `Real.sin` means to the kernels | `kernelsResolve_needed` |

`envTags_needed` also shows why `openedClosed` needs the tags of private leaves (which
names the dependency's run read in the environment): its final run passes `WeakClosed`,
the same check without tags.

Not needed (`…_needed_only`):

- `depsPrivate`: a public dependency's leaves cannot be opened as private ones;
- `exportsIn`: it is about what the owner wanted published, not about soundness;
- `coneEnv`, `namesUnique`: kernels already refuse unknown and duplicate names (A6);
- verifier `kernelsListed`: implied by `imageListed`, A4 and A5;
- verifier `recent`: the model has no time.

## What is not modelled

- **Lean.** Statements are syntax, read only for the names they mention; what they mean
  is a parameter (any `Prop`-valued semantics) constrained by A7 and A8. `Sanity/` uses
  evaluated equations over numbers, names and sums (`toySem`, local by `toy_local`).
  There is no semantics for Lean itself, nor universes, inductive types, recursors or
  literals.
- **Openings.** Definitions are always opened in full (the design forbids anything else
  for dependencies); names are unique in a run, so diamonds (a declaration opened from
  two dependencies) are not modelled.
- **The rest.** How an absence proof is checked against the sorted environment tree
  (`noShadowing` is its result); leaf origins; `note`; `env_require`; list expiry and
  rollback; revocation; P3 as indistinguishability.

## What else is trusted

From StrandsLean (pinned in `lakefile.toml`), the definitions used in the statements:
`Node`, `SignedTerm` (`⊕`, `⊖`), `Node.unsTerm`, `Bundle`, `IsBundle`, `BundleInSS` and
`TermSig`. Their lemmas are used only in proofs.

## Build

```
lake exe cache get   # Mathlib build cache
lake build
lake env lean Axioms.lean
```

Lean `v4.36.0`, Mathlib `v4.36.0`.
