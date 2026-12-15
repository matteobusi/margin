# Margin protocol model

A symbolic model of Margin's protocol as a strand space, on top of
[StrandsLean](https://github.com/matteobusi/strandslean), with machine-checked proofs of
its security properties. The design it models is `docs/protocol.md`.

## How to audit

Read two files, in this order. Nothing else needs reading.

1. **`MarginModel/Protocol.lean`: the model.** All definitions the properties depend on,
   with no proofs: data and what declarations mean, interface trees and their hash,
   messages, the attacker and the honest roles, each check of Margin's image and of the
   verifier, the assumptions about kernels, and the conclusions. Its header explains how
   the checks connect to the strand space. The assumptions (A1–A8) are marked where they
   enter.
2. **`MarginModel/Properties.lean`: the properties.** Every property, its full statement
   and its named hypotheses. Each statement is checked against its proof: if it differed
   from what is proved, the file would not build.

Then check that the properties are not vacuous, that each check is needed, and that
nothing else is assumed:

3. **`MarginModel/Sanity.lean`** and the files it lists: an honest execution satisfying
   every hypothesis, and one attack per needed check.
4. **`lake env lean Axioms.lean`**: each property and attack depends only on `propext`,
   `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or `axiom`
   in the model.

`MarginModel/Proofs/` holds the proofs: Lean checks them, no reading needed.

## Properties

| Property | Statement |
|---|---|
| `keys_secret` | the key of an uncompromised principal is never seen |
| `signatures_authentic` | a seen signature of an uncompromised principal was approved by it |
| `receipts_valid` (P1, P2, P4) | every seen receipt is valid: a run made it, its approvals are genuine, and its dependency receipts are valid |
| `proofs_not_transmitted` | the proofs a prover keeps are never sent (weaker than P3: P3, indistinguishability, is not proved) |
| `public_entries_proof_free` | theorems mean their statement: public entries carry no proof |
| `openings_sound` | an audit path to the root proves the leaf is in the tree |
| `verifier_sound` | under A4, an accepted receipt gives everything in `Accepted`: a listed image and environment; the owner's approval and that of every module of another owner in `uses`; a good tree of runs for every kernel the journal lists; leaves that are exactly the final interface; and, if kernels resolve names (A6), leaves that **mean what the kernels checked** |
| `published_true` | for any semantics `S` of statements (each statement means a `Prop`, given what its names mean) in which meaning is local (A8): under A4, if kernels resolve names (A6) and are sound for `S` (A7), and correct environments state only true things, every published leaf holds in `S`, its names read as a reader reads them |
| `…_needed_only` | the two above, for an image and a verifier that skip the checks the properties do not need |

## What each check is for

Every check of `docs/protocol.md` is in `Protocol.lean`, one constructor of `Check` or
`VCheck` each. `Sanity/` drops them one at a time.

| Check | Without it | Theorem |
|---|---|---|
| `envOpened` | the kernels get a declaration the environment does not have (`False`) | `envOpened_needed` |
| `depsSameImage` | a dependency of the attacker's image is used, one level down | `depsSameImage_needed` |
| `depsSameEnv` | a dependency checked over a bad environment is used | `depsSameEnv_needed` |
| `depReceipts` | a made-up dependency is used | `depReceipts_needed` |
| `openedOnRoot` | a declaration of no dependency is opened | `openedOnRoot_needed` |
| `openedClosed` | a theorem of one dependency is read with another dependency's `x`, or with the environment's `Real.pi` where its dependency had its own | `openedClosed_needed`, `envTags_needed` |
| `openedDefsFull` | no attack: the proofs need it (see below) | — |
| `kernelsAccept` | an unchecked `False` is published | `kernelsAccept_needed` |
| `axiomsOK` | a `False` proved with `sorryAx` is published | `axiomsOK_needed` |
| `ifaceInPool` | the interface holds a `False` the run never declared | `ifaceInPool_needed` |
| `coneClosed` | a definition a statement mentions is not shown | `coneClosed_needed` |
| `noShadowing` | a module's own `Real.pi` reads as the environment's | `noShadowing_needed` |
| `kernelsNonempty` | no kernel checked anything, and a verifier with an empty policy accepts | `kernelsNonempty_needed` |
| `depApprovals` | a module of another owner is used without approval | `depApprovals_needed` |
| `finalApproval` | a final receipt names an owner who never approved it | `finalApproval_needed` |
| verifier `signed` | an untrusted signer's lists accept the attacker's image | `signed_needed` |
| verifier `imageListed` | the attacker's image is accepted (empty policy; with a policy, `kernelsListed` also refuses it) | `imageListed_needed` |
| verifier `isPublic` | a module receipt is accepted as a result its owner never approved | `isPublic_needed` |
| verifier `selfId` | a final run that required the attacker's image of its dependencies is accepted | `selfId_needed` |
| verifier `envListed` | a run over a bad environment is accepted | `envListed_needed` |
| verifier `allLeaves`, `distinct` | a definition a statement mentions is not shown | `allLeaves_needed`, `distinct_needed` |
| verifier `onRoot` | a leaf the interface does not have is shown | `onRoot_needed` |
| verifier `policy` | restated in the conclusion (`Accepted.policy`) | — |
| assumption A6 | with every check: a private `Real.pi` changes what the environment's `Real.sin` means to the kernels | `kernelsResolve_needed` |

Not needed by the properties (`…_needed_only`): `depsPrivate` (a public dependency's
leaves cannot be opened as private ones), `exportsIn` (it is about what the owner wanted
published, not about soundness), `coneEnv` and `namesUnique` (kernels already refuse
unknown and duplicate names, A6), `defsInFull` (implied by `openedDefsFull` and
`ifaceInPool`), verifier `kernelsListed` (implied by `imageListed`, A4 and A5) and
`recent` (the model has no time).

`envTags_needed` also shows that `openedClosed` needs the tags in private leaves (which
names the dependency's run read in the environment): its final run passes `WeakClosed`,
the check without tags.

`openedDefsFull` has no attack. A definition opened as a statement is an unknown constant
to the kernels, which is safe; but the model reads a name by its declaration, so a
statement about an opaque name does not hold in it, and the proof of `published_true`
needs every opened definition in full. Requiring it costs nothing: Margin's prover never
opens a definition as a statement.

## What is not modelled

Lean's type theory. Statements are syntax that the protocol reads only for the names they
mention; what they mean is a parameter `S` (any `Prop`-valued semantics), constrained
only by A7 and A8. `Sanity/` instantiates it with evaluated equations over numbers, names
and sums (`toySem`, local by `toy_local`), which is also how the attacks observe `False`.
There is no instance for Lean itself: it would need Lean's type theory in the model.
Universes, inductive types (one declaration that defines several names), recursors and
literals are not modelled.

Also not modelled: diamonds (the same declaration opened from two dependencies; names
must be unique in a run); how the guest checks an absence proof against the sorted
environment tree (the check `noShadowing` is its result); leaf origins; `note`;
`env_require`; list expiry and rollback; revocation; P3 as indistinguishability.

## What else is trusted

From StrandsLean (pinned in `lakefile.toml`), the definitions used in the statements:
`Node`, `SignedTerm` (`⊕`, `⊖`), `Node.unsTerm`, `Bundle`, `IsBundle`, `BundleInSS` and
`TermSig` (in `StrandsLean/Common/Strands.lean`, `Bundles.lean`,
`EmbeddedTraceStrands.lean`). Their lemmas are used only in proofs.

## Build

```
lake exe cache get   # Mathlib build cache
lake build
lake env lean Axioms.lean
```

Lean `v4.36.0`, Mathlib `v4.36.0`.
