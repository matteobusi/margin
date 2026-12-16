# Margin protocol model

A symbolic model of Margin's protocol (`docs/protocol.md`) as a strand space, on top of
[StrandsLean](https://github.com/matteobusi/strandslean), with machine-checked proofs.

## How to audit

1. **`MarginModel/Protocol.lean`**: every definition, no proofs. Its header explains how
   the parts connect; assumptions A1–A9 are marked where they enter.
2. **`MarginModel/Properties.lean`**: every property, with its complete statement. If a
   statement differed from what is proved, the file would not build.
3. **`MarginModel/Sanity.lean`** and the files it lists: an honest execution that
   satisfies every hypothesis, and an attack for each check the properties need.
4. **`MarginModel/Formats.lean`**: the byte formats, as Lean definitions, with proofs
   that every encoding reads back one way and that A2 holds for them unless SHA-256 has
   a collision. CE's bytes are left to `margin-core`: only what CE must satisfy is
   fixed (a non-normative draft shows it can be met).
5. **`lake env lean Axioms.lean`**: everything depends only on `propext`,
   `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or `axiom`.

`MarginModel/Proofs/` needs no reading: Lean checks it.

## Properties

| Property | Statement |
|---|---|
| `keys_secret` | the key of an uncompromised principal is never seen |
| `signatures_authentic` | a seen signature of an uncompromised principal was approved by it |
| `receipts_valid` (P1, P2, P4) | every seen receipt is valid: a run made it, its approvals are genuine, its dependency receipts are valid |
| `proofs_not_transmitted` | the proofs a prover keeps are never sent (weaker than P3, indistinguishability, which is not proved) |
| `openings_show_one_leaf` | a run's salt is never sent, and a leaf's salt is seen only if that leaf was opened; with a fresh salt per run, unopened leaves on an audit path confirm no guess |
| `public_entries_proof_free` | public entries carry no proof |
| `openings_sound` | an audit path to the root proves the leaf is in the tree |
| `verifier_sound` | under A4, an accepted receipt gives `Accepted`: a listed image and environment; the approvals of the owner and of every other owner whose modules were used; a good tree of runs for every kernel the journal lists; leaves that are exactly the final interface; and, if a clause of the policy has only kernels that resolve names (A6), leaves that mean what the kernels checked |
| `published_true` | for any semantics of statements in which meaning is local (A8): under A4, A6, A7 with A9 (for the kernels of one policy clause) and correct, closed environments, every published leaf holds, read as a reader reads it |
| `…_needed_only` | the two above, for an image and a verifier that skip the checks not needed |

## What each check is for

Each check is one constructor of `Check` (the image) or `VCheck` (the verifier), with the
name it has in `docs/protocol.md`.

| Check | Without it | Attack |
|---|---|---|
| `envOpened` | the kernels get a declaration the environment does not have | `envOpened_needed` |
| `envClosed` | the environment's `Real.sin` is given without its `Real.pi`; the kernels trust their context | `envClosed_needed` |
| `depReceipts` | a made-up dependency is used | `depReceipts_needed` |
| `depsSameImage` | a dependency of the attacker's image is used, one level down | `depsSameImage_needed` |
| `depsSameEnv` | a dependency checked over a bad environment is used | `depsSameEnv_needed` |
| `openedOnRoot` | a declaration of no dependency is opened | `openedOnRoot_needed` |
| `openedClosed` | a dependency's theorem is read with another dependency's `x` | `openedClosed_needed` |
| `fresh` | a module's own `Real.pi` reads as the environment's (final run), or a dependency's own `Real.pi` is read as the environment's (module run) | `fresh_needed`, `freshDep_needed` |
| `notReserved` | a module declares its own built-in name; the kernels compute on the built-in, a reader reads the module's | `notReserved_needed` |
| `namesUnique` | `Real.pi` is given to the kernels twice; they trust their context | `namesUnique_needed` |
| `kernelsAccept` | an unchecked `False` is published | `kernelsAccept_needed` |
| `axiomsOK` | a `False` proved with `sorryAx` is published | `axiomsOK_needed` |
| `ifaceInPool` | the interface holds a `False` the run never declared | `ifaceInPool_needed` |
| `coneClosed` | a definition a statement mentions is not shown | `coneClosed_needed` |
| `depApprovals` | a module of another owner is used without approval | `depApprovals_needed` |
| `finalApproval` | a final receipt names an owner who never approved it | `finalApproval_needed` |
| verifier `signed` | an untrusted signer's lists accept the attacker's image | `signed_needed` |
| verifier `imageListed` | the attacker's image is accepted (by a verifier that also skips `kernelsListed`) | `imageListed_needed` |
| verifier `isPublic` | a module receipt is accepted as a result | `isPublic_needed` |
| verifier `selfId` | a final run that required the attacker's image of its dependencies is accepted | `selfId_needed` |
| verifier `envListed` | a run over a bad environment is accepted | `envListed_needed` |
| verifier `allLeaves`, `distinct` | a definition a statement mentions is not shown | `allLeaves_needed`, `distinct_needed` |
| verifier `onRoot` | a leaf the interface does not have is shown | `onRoot_needed` |
| verifier `policy` | restated in the conclusion (`Accepted.policy`) | — |

Not needed (`…_needed_only`):

- `depsPrivate`: a public interface's leaves have another format and cannot be opened;
- `exportsIn`: it is about what the owner wanted published, not about soundness;
- `coneEnv`: implied by A6;
- `kernelsNonempty`: implied by a sound policy (A7); the guest fails early with it;
- verifier `kernelsListed`: implied by `imageListed`, A4 and A5;
- verifier `recent`: the model has no time.

## What is not modelled

- **Lean.** The syntax of statements and bodies is a parameter (`Syntax`): the protocol
  reads them only for the names they mention, so the properties hold for any syntax,
  Lean's included. What statements mean is a parameter too (any `Prop`-valued
  semantics), constrained by A7 and A8. Names are numbers (only their equality matters).
  Declarations are definitions and theorems; a theorem means its statement. `Sanity/`
  uses a toy syntax (numbers, names and sums) and evaluates equations (`toySem`, local
  by `toy_local`). There is no semantics for Lean itself: that Lean's meets A8 and that
  its kernels meet A6 and A7 are assumptions.
- **Inductive blocks.** Each declaration defines one name; a block is modelled as its
  names, in order (types, constructors, recursor), each a separate declaration. Every
  check is per name, so nothing the properties use is lost, and the model allows more
  than the protocol (a block's names opened separately), so the properties hold of it
  a fortiori.
- **Openings.** Environment declarations may be opened as statements only
  (`stmtOnly`); A9 is part of A7, which holds over every completion of the kernels'
  reading (the toy semantics satisfies it: `holds_mono`). Dependency definitions are
  always opened in full (the design forbids anything else), dependency theorems as
  statements; cones follow statements and definition values only, as in the design.
- **Formats.** In the protocol model, hashes are numbers, injective with disjoint
  ranges (A2). `Formats/` defines the bytes and reduces A2 to SHA-256 collisions; the
  two are connected by the field names of `HashFn`, not by an instance (the model's
  declarations are a structure over any syntax; the formats' are CE's, whose bytes are
  not fixed). That a salted leaf hides its declaration from
  whoever lacks its salt is not modelled, only who gets which salt. Absence proofs are
  their result (`fresh`); the guest's private input and the trust lists' JSON are not
  in `Formats/`.
- **The rest.** Leaf origins; `note`; `env_require`; time, list expiry and rollback;
  revocation; P3 as indistinguishability.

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
