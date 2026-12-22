# Margin protocol model

A machine-checked model of Margin's protocol (`docs/protocol.md` on branch
`design/protocol`; the copy on this branch is an older draft), in Lean, on top of
[StrandsLean](https://github.com/matteobusi/strandslean).

## What is proved

The protocol is modelled as a *strand space*: every participant, the attacker included,
is a list of messages it sends and receives, and an *execution* is any way of putting
them together in which every message received was sent. For every execution:

> **Soundness.** If a verifier accepts a receipt that it received, the receipt is of
> Margin's image and lists a kernel; the verifier is shown exactly the statements the
> receipt claims; and each was checked by every kernel the receipt lists: a finite tree
> of kernel acceptances leads down to the environment.
>
> **Truth.** So, if one of those kernels is sound and the environment is true, each
> statement shown is true.
>
> **Approval.** The receipt's owner approved publishing it, and every owner whose
> modules it says it uses approved citing them (unless compromised).
>
> **Attribution.** Every owner whose module is in the receipt's tree of runs is named by
> the receipt.
>
> **Completeness.** A verifier accepts every receipt of a run of a good image that it
> admits (it trusts the image and the environment, and the receipt is public), shown
> all that the receipt claims. So soundness is not had by accepting nothing.
>
> **Zero knowledge.** An honest prover sends the same message for all the runs with the
> same view: the same statements, kernels, environment and owners. So nothing else shows:
> not its proofs, its private lemmas, or what it opened of the environment.
>
> **Hiding.** Two runs that agree but for some private leaves, whatever these say, commit
> journals that look the same, if nobody opened those leaves or stole the run's salt.
> (This assumes A3, a hiding hash.)

All are stated in layer 1, over abstract kernels and journals, and hold for every layer
below, as a more concrete layer keeps them. For Margin (layer 2), under its assumptions,
"sound kernel" and "true environment" hold, so the shown statements are true, read as a
reader reads them.

The attacker controls the network, has the keys of compromised principals, runs any image,
Margin's included, on any private input, and makes receipts of its own images at
will, and may steal the salts of runs. It cannot break signatures or
zero-knowledge proofs (A1, A2).

## How to check it

Lean checks every proof. A reader checks only what the theorems say: layer 1, then one
statement of layer 2 and the definitions it names.

1. **The contract**: `MarginModel/Abstract/Protocol.lean` (the participants, the
   attacker, the kernels, and what a layer must give: `Refinement`), and the goal at the
   top of `Abstract/Properties.lean`: P1–P8 (`Refinement.soundness`, `.truth`,
   `.approval`, `.attribution`, `.completeness`, `.zero_knowledge`, `.hiding`, and
   `Properties.receipts_valid`), and `Refinement.restrict`.
2. **What layer 1's words mean for Margin**: one statement, `margin_fills`
   (`Spec/Refinement.lean`), and the definitions it names, in `Spec/Kernels.lean`: what a
   kernel accepts (`kernels`), the base (`envBase`), what a receipt claims (`claims`),
   what runs show (`SameView`), and what they show without some leaves' keys (`Sealed`,
   `blind`). A layer could make the goal trivial with a base of every statement, no uses,
   a verifier that admits nothing, runs that never have the same view, or a `blind` that
   forgets everything: Lean cannot see that, so these definitions are worth the reading.
3. **What "true" means**: `ShownTrue` and `shown_true` (`Spec/Refinement.lean`), and
   the assumptions they use (`Assumptions`, `Spec/Meaning.lean`). The assumptions are
   the trust base; the table "Assumptions" below says who guarantees each.
4. **That each layer gives a `Refinement`**, by its type:

   ```lean
   margin X lists : Refinement (guest X.P X.Good) X.Good X.KP X.Ap (kernels X.P) TrustLists
   Algorithms.implementation X K nh hH lists :  -- nh.name is the hash of names
     Refinement (image X.P K nh X.Good) X.Good X.KP X.Ap (kernels X.P) AInput
   ```

   for every setting `X` with correct trust lists (`lists`, A6), and (layer 3) an
   injective hash of names (`hH`, A5). Two things in these
   types are not checked by Lean: that the verifier they use (`VAccepts`, `verify`) is
   the one `docs/protocol.md` specifies, and accepts honest runs
   (`Sanity.honest_accepted`); and that the good images run the guest (A4). For the Rust
   core, both are proved: see layer 4, `../core/README.md`.
5. **`lake env lean Axioms.lean`**: no `sorry`, and only Lean's standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`).

Also trusted: Lean, and the StrandsLean definitions the contract uses ("What else is
trusted").

## Layers

| Layer | What it says | Files |
|---|---|---|
| 1, the contract | the participants, the attacker, abstract kernels, what a layer must give, and the goal: soundness and zero knowledge, kept by refinement; other properties of every execution | `Abstract/` |
| 2, Margin's protocol | the data, Margin's guest and its checks, the verifier and its checks, kernels and claims, what statements mean; the refinement of layer 1 (`margin`) | `Spec/` |
| 3, concrete | each role as a function that runs (`Algorithms/`), the bytes (`Formats/`), links between them (`Link/`); the refinement (`Algorithms.implementation`) | `Concrete/` |
| 4, the Rust code | the guest's and the verifier's checks, translated by Aeneas; the refinement (`MarginCore.core`), of layer 2 directly | `../core` |

A layer fixes layer 1's parameters (journals, private inputs, kernels, what receipts
claim, owners and uses, what the verifier accepts and admits, which runs differ only in
what is private or in sealed parts, what a journal shows without some keys) and proves
seven facts, each about one role alone: the verifier accepts only receipts of good images
that list a kernel, shown
exactly their claims (`accepts_claims`), and only approved journals of valid receipts
(`accepts_approved`); a run names the owners of its dependencies (`run_names_deps`);
the verifier accepts what it admits (`admits_accepted`); a tree of runs of a good image
claims only checked statements (`claims_checked`); a good image's journal does not
depend on what is private (`proof_free`), and is the same once blinded whatever the sealed
parts hold (`sealed_blind`). Layer 1 proves the goal from them, for every execution. Layer 2
proves `claims_checked` and `accepts_approved` with an invariant of its guest (`GoodTree`: a
journal comes from a good tree of runs); the invariant is a proof device, not part of
the contract. Layer 3 refines layer 2 (`Refinement.restrict`): its image runs only as
layer 2's guest does (`image_refines`), and `verify` accepts only what layer 2's verifier
accepts (`verify_sound`), and accepts what it admits (`receipt_checks`, given the hash of
names injective); zero knowledge carries over because a guest with fewer runs
has fewer pairs of runs to compare. In the other direction, `Algorithms.run_complete`:
an honest input is committed. Layer 4, the Rust code (`../core`), refines layer 2 directly: it
checks a proposed journal and interface where layer 3 computes them.

`MarginModel/Sanity/` shows that the properties are not vacuous: an honest execution
that meets every hypothesis, an admitted receipt (`Sanity.honest_admitted`), two runs
with the same view but other proofs, private lemmas and openings (`Sanity.honest_zk`) or
that agree but for one sealed leaf (`Sanity.honest_sealed`), and an attack for each check the properties need.

## Properties

**The guarantees are all in layer 1.** Lower layers hold three other kinds of fact:
how they meet layer 1's obligations, checks of the design, and steps of proofs.

**Guarantees** (layer 1, `Abstract.Refinement`), for every refinement and execution:

| | Property | Statement |
|---|---|---|
| P1 | `soundness` | a receipt that a verifier received and accepts is of a good image and lists a kernel; the verifier is shown exactly the statements the receipt claims, each checked by every kernel the receipt lists, from the receipt's base |
| P2 | `truth` | so, for any notion of truth for which one listed kernel is sound and the base is true, every statement shown is true |
| P3 | `approval` | the receipt's owner approved publishing it, and every owner it says it uses approved citing them (unless compromised) |
| P4 | `attribution` | every owner whose journal is in the receipt's tree of runs is named by the receipt |
| P5 | `completeness` | a verifier accepts every receipt of a run of a good image that it admits, shown all it claims |
| P6 | `zero_knowledge` | an honest prover of a good image sends the same message for inputs with the same view: whatever its proofs and what else is private |
| P7 | `hiding` | two runs on inputs that agree but for parts sealed under keys that nobody opens, of a run whose seed is not stolen, commit journals that look the same, for any notion of looking the same that satisfies A3 |
| P8 | `Properties.receipts_valid` | every seen receipt of a good image was made by a tree of runs (composition) |
| | `restrict` | a guest with fewer runs and a verifier with fewer acceptances, which accepts what it admits, give a refinement with the same claims, kernels, owners, views and seals: P1–P7 carry over |

Layer 1 also proves, of every execution, the facts the guarantees rest on:
`keys_secret`, `signatures_authentic`, `received_authentic` and
`openings_show_one_part` (a part's key is seen only if its owner opened it or the seed of
its run was stolen, given a fresh seed per run).

**How each layer meets layer 1** (the obligations of `Refinement`):

| Obligation | Layer 2 (`margin`) | Layer 3 (`implementation`) |
|---|---|---|
| `accepts_claims` | `margin_accepts_claims` | by `restrict`: `verify_sound` |
| `accepts_approved` | from `GoodTree` (`guest_preserves`) | by `restrict` |
| `run_names_deps` | `margin_run_names_deps` | by `restrict` |
| `admits_accepted` | `margin_admits_accepted` | `receipt_checks` (needs the hash of names injective) |
| `claims_checked` | `margin_claims_checked` | by `restrict`: `image_refines` |
| `proof_free` | `margin_proof_free` | by `restrict` |
| `sealed_blind` | `margin_sealed_blind` | by `restrict` |

For Margin, under its assumptions, "a sound kernel" and "a true base" hold
(`kernels_sound`, `envBase_true`), so `true` gives `shown_true`: every shown statement
holds, read as a reader reads it (`ShownTrue`; `shown_true`, and `system_true` for
layer 3).

**Checks of the design**, not guarantees:

| Fact | What it shows |
|---|---|
| `Sanity/` attacks (table "What each check is for") | each check the guarantees need is necessary |
| `Design.verifier_sound_needed_only`, `shown_true_needed` | the checks not needed (`depsPrivate`, `depsUsed`, `exportsIn`, `coneEnv`, `kernelsNonempty`, verifier `listsOK`, `kernelsListed`) are not needed |
| `Sanity.honest_*`, `toy_assumptions`, `lists_satisfiable` | the hypotheses can hold: an honest execution is accepted (`honest_accepted`) and admitted (`honest_admitted`); two runs have the same view (`honest_zk`), or agree but for one sealed leaf (`honest_sealed`); `blind` keeps different published statements different (`honest_blind`); all assumptions hold together; A6 can hold for every configuration with correct pinned entries |
| `Algorithms.openLeaf_ok` | an owner's opening passes the citer's `openedOnRoot` |

**Steps of proofs**, kept because they are useful to read: `verifier_sound` (what an
accepted receipt gives in layer 2's terms: `Accepted`, under A6 only),
`published_attributed` (each published leaf was declared by a run whose owner is named),
`entries_proof_free` and `Algorithms.journal_proof_free`, `Formats.DeclForm.entry_proof_free`
(an opening, a journal and a statement form carry no proof), and the `Link/` lemmas.

## Assumptions: who guarantees them

Every hypothesis of the properties, and why the verifier does not check it. A hypothesis
the verifier could check would be a check instead (as `configOK` is). The properties of
Margin are stated for a `Setting` (parameters, `Good`, `GoodEnv`, `KP`, `Ap`, the
verifier's configuration); `shown_true` takes the assumptions bundled
(`Assumptions`: A6, A7, A8, correct environments), `verifier_sound` only A6 (`lists`).
`Sanity.toy_assumptions` shows that all of them hold together.

| Hypothesis | About | Guaranteed by | Can the verifier check it? |
|---|---|---|---|
| `Execution` | what principals can do (A1, A2) | cryptography, the roles | no |
| `Refinement.KeysHide` (A3, only for P7) | someone without the keys `sealKey m k`, `k ∈ ks`, learns only `blind m ks j` of a journal `j`, and a key shows neither the seed nor another key; for Margin, a root, the audit paths and places of other leaves, and their salts show nothing of a leaf whose salt one lacks | the hash, salts of 32 random bytes, fresh for each run | no |
| A4, good images run the guest (`guest`, `image`) | Margin's image | for what the core checks, the proof of layer 4 (`../core`), if the code around it is correct (`../shell/README.md` lists what must be true of it) | no |
| `Commitment` (A5), `HashLaws` (layer 3) | roots bind their leaves | SHA-256, with the domains of `Formats/` | no |
| `TrustedLists` (A6) | Margin's list key and the lists it signs, from the verifier's `minSeq` on (older ones may be wrong); the verifier's pinned entries | Margin (key kept secret, correct lists), or the verifier's operator, who recomputed the pinned entries (`--recheck`); non-vacuous (`lists_satisfiable`) | no: it can only recompute entries, which is pinning |
| `SoundPolicy` (A7) | which kernels are sound | the verifier's choice of policy | no: trust in kernels |
| `KernelsSound` (A7) | kernels, statement-only openings included | kernel authors, reviews | no |
| `Link/`: `ι` injective; no two declarations define a name (`hu`); the name tree lists every name (`hall`) and is strictly sorted (`hs`); a declaration defines a name | reading layer 2 off the bytes | CE (names are countable); A6 (for environment declarations, including a block with no types); the guest refuses a user block with no types | no: the guest checks only that an absence proof's neighbours are adjacent and bracket the name, not the tree's order or completeness |
| `EnvsCorrect`, `EnvsClosed` (A6) | trusted environments | Lean's kernel on the export, Margin or the operator who computed the environment again | no |
| `Semantics.Local` (A8) | Lean's meaning | Lean | no |
| `Received` | what the verifier got | itself | given |

## What each check is for

Each check is one constructor of `Check` (the image) or `VCheck` (the verifier), with the
name it has in `docs/protocol.md`.

| Check | Without it | Attack |
|---|---|---|
| `envOpened` | the kernels get a declaration the environment does not have; or the environment's `unsafe def bad : 0 = 1 := bad`, which A6 does not vouch for | `envOpened_needed`, `envSafe_needed` |
| `envClosed` | the environment's `Real.sin` is given without its `Real.pi`; the kernels trust their context | `envClosed_needed` |
| `depReceipts` | a made-up dependency is used | `depReceipts_needed` |
| `depsSameImage` | a dependency of the attacker's image is used, one level down | `depsSameImage_needed` |
| `depsSameEnv` | a dependency checked over a bad environment is used | `depsSameEnv_needed` |
| `openedOnRoot` | a declaration of no dependency is opened | `openedOnRoot_needed` |
| `openedClosed` | a dependency's theorem is read with another dependency's `x` | `openedClosed_needed` |
| `fresh` | a module's own `Real.pi` reads as the environment's (final run), or a dependency's own `Real.pi` is read as the environment's (module run) | `fresh_needed`, `freshDep_needed` |
| `notReserved` | a module declares its own built-in name; the kernels compute on the built-in, a reader reads the module's | `notReserved_needed` |
| `userKinds` | a module's `unsafe def bad : 0 = 1 := bad` is accepted and published (that no declaration is assumed is implied by `axiomsOK` and `fresh`) | `userSafe_needed` |
| `namesUnique` | `Real.pi` is given to the kernels twice; they trust their context | `namesUnique_needed` |
| `kernelsAccept` | an unchecked `False` is published | `kernelsAccept_needed` |
| `axiomsOK` | a `False` proved with `sorryAx` is published; a name that resolves to nothing would add no axioms, so it refuses the run | `axiomsOK_needed` |
| `ifaceCone` | the interface holds a `False` the run never declared | `ifaceCone_needed` |
| `coneClosed` | a definition a statement mentions is not shown | `coneClosed_needed` |
| `depApprovals` | a module of another owner is used without approval | `depApprovals_needed` |
| `finalApproval` | a final receipt names an owner who never approved it | `finalApproval_needed` |
| verifier `signed` | lists signed by a key other than Margin's accept the attacker's image | `signed_needed` |
| verifier `configOK` | with an empty kernel policy, a receipt that lists no kernel is accepted (of an image that also skips `kernelsNonempty`) | `configOK_needed` |
| verifier `recent` | an old list, signed before Margin knew that an image is bad, accepts it | `recent_needed` |
| verifier `imageListed` | the attacker's image is accepted (by a verifier that also skips `kernelsListed`) | `imageListed_needed` |
| verifier `isPublic` | a module receipt is accepted as a result | `isPublic_needed` |
| verifier `selfId` | a final run that required the attacker's image of its dependencies is accepted | `selfId_needed` |
| verifier `envListed` | a run over a bad environment is accepted | `envListed_needed` |
| verifier `formats` | a run over an environment listed for another format version, which to this version's guest has a theorem of `False`, is accepted | `formats_needed` |
| verifier `allLeaves` | a leaf the interface does not have is shown | `allLeaves_needed` |
| verifier `policy` | restated in the conclusion (`Accepted.policy`) | — |

Not needed (`…_needed_only`):

- `depsPrivate`: a public interface's leaves have another format and cannot be opened;
- `depsUsed`: about what `uses` claims, not soundness (a dependency nothing is opened
  from adds nothing to the run);
- `exportsIn`: that exports are the module's own names, and published; with `ifaceCone`
  it makes the interface exactly the cone of the exports, so the guest's computation is
  determined. It is not consent: a citer's `def w := L` puts a cited `L` in its cone;
- `coneEnv`: implied by `coneClosed`, `axiomsOK` (every name a declaration mentions
  resolves) and `openedClosed`;
- `kernelsNonempty`: implied by `configOK` and `policy`; the guest fails early with it;
- verifier `listsOK`: makes a revocation mean one thing to every verifier;
- verifier `kernelsListed`: implied by `imageListed`, A6 and A4.

## What is not modelled

- **Lean.** The syntax of statements and bodies is a parameter (`Syntax`): the protocol
  reads them only for the names they mention, so the properties hold for any syntax,
  Lean's included. What statements mean is a parameter too (any `Prop`-valued
  semantics), constrained by A7 and A8. Names are part of the syntax
  (`Syntax.Name`): layer 2 uses only their equality; layer 3 orders leaves and lists
  axioms by their hash (`nh`, a parameter of layer 3; private leaves by a salted one),
  which honest runs need injective on their names (A5).
  Declarations are definitions, theorems and axioms (refused in modules); a theorem means
  its statement. `Sanity/`
  uses a toy syntax (numbers, names and sums) and evaluates equations (`toySem`, local
  by `toy_local`). There is no semantics for Lean itself: that Lean's meets A8 and that
  its kernels meet A7 are assumptions.
- **Inductive blocks.** A declaration defines several names (`Decl.names`: its key, then
  `aux`), so a block is one declaration, opened, resolved and checked as a whole; every
  check is per name (`Sanity/Owners.lean` cites a block). How a kernel names a block's
  recursors is not modelled: A7 reads each kernel as adding exactly `names(d)`.
- **Openings.** A dependency opening is an entry (`entry(d)`: a theorem's statement,
  anything else in full, with its kind), which is what its leaf commits: the kind cannot
  be changed, a definition cannot be opened without its body, and no leaf commits to a
  proof. Environment declarations may be opened as statements only (`stmtOnly`); their part
  of A7 holds over every completion of the kernels' reading (the toy
  semantics satisfies it: `holds_mono`). Cones follow statements and definition values
  only, as in the design. An environment opening is the environment's declaration (or
  its statement); that the bytes give the kernels exactly that is
  `Formats.envOpening_sound`.
- **Versions.** The model is one format version: `P` (`Ax`, the built-in names, the
  formats) and `Good`, `GoodEnv` are that version's, and A6 (`ListOK`) speaks only of
  entries listed for it. Entries of other versions may be in the lists, and `formats`
  refuses them. That every image of a version has the same `P` is A6 and A4.
- **Identifiers.** Principals, images, kernels (and other checkers), modules and hashes
  each have their own type, so the model cannot use one for another. Each split is
  justified by the bytes: owners are hashes with their own domain at fixed places;
  image IDs are the zkVM's, bound by receipts (A1); kernel and module IDs sit at fixed
  places of encodings that read back one way. All hashes share one type: an
  environment root and an interface root are both 32 free bytes, and only A5's domains
  keep them apart, so the model keeps that confusion expressible.
- **Concrete choices.** Layer 2 (`Spec/`) names no hash function, signature scheme,
  encoding, version string, data structure or tool. Interface leaves are committed with
  any binding commitment (`Commitment`: the root fixes the list, a verified proof is for
  a leaf of it); layer 3 gives the one the bytes use (`Algorithms/Merkle.lean`: a Merkle
  tree of RFC 9162's shape, proved binding from `HashLaws`, `Algorithms.merkle`), and
  orders hashes as numbers.
  What layer 2's notions are in Lean (safe, assumed, `Ax`, built-ins) is in
  `Link/Decl.lean`. The hash of names is a parameter of layer 3 only (`nh` of `run`
  and `verify`); layer 2 keeps the name hashes of `ImageEntry.axioms` as list data,
  which only layer 3 reads.
- **Formats.** In layer 2, A5 is a binding commitment (`Commitment`). Layer 3 builds it
  from a Merkle tree whose hashes are atoms, injective with disjoint ranges
  (`HashLaws`): an idealization no function from unbounded bytes to 32 bytes meets.
  `Formats/` defines the bytes and proves each law of `HashLaws` for them unless two of
  the inputs involved collide (`CollisionIn sha S`, `S` explicit and finite: a collision
  one could exhibit, not the pigeonhole one that always exists), and that a statement
  form is determined by the key, universe parameters, type and kind and is the same
  whatever the proof, so no leaf commits to a proof (`DeclForm.header_proof_free`).
  `Link/` shows the bytes' trees are layer 3's `Tree.ofList` (both RFC 9162's) and reads layer 2's
  declarations and `envDecl` off CE and an environment's bytes. Not linked yet: layer
  2's `envDecl` is not instantiated with `Link.envDeclOf`; `env_root` is not composed
  with the declaration and name roots (`Formats.envRoot_inj` is separate); no byte-level
  guest maps a `Formats.Input` to a layer-2 input; dependency openings, leaf salts, the
  journal's bytes and the verifier's inputs; layer 2's leaves and `Formats.leafHash`
  (`root_ofList_link` takes any leaf hash), so what `allLeaves` needs is not composed;
  the size of each named input set (a tree of more than `2^256` leaves collides by
  pigeonhole: `root_inj` is meaningful for real sizes only); and leaf order (layer 3 sorts by name, the
  bytes by name hash: any strict order on names does for the proofs, and the link's
  injective `ι` cannot follow hash order on all names). The trust lists' JSON is not in
  `Formats/`.
- **Zero knowledge.** Proofs are in the private input, never in a message, and the goal
  says a good image's journal depends only on its view (`SameView`). That a receipt shows
  only its journal is A1. P6 compares two runs that received the same messages: hiding
  which receipts of its own modules a prover used needs those receipts kept private.
- **Hiding leaves.** That a root, and the audit paths, places and salts of other leaves,
  hide every leaf whose salt one lacks is A3, an assumption on the hash, as A1 is on the
  proofs. A symbolic model can only assume it. `hiding` proves the rest: the sealed leaves
  are the only difference, and a salt nobody opens is never seen, unless the run's salt is
  stolen (`Pen.steal`; `Sanity.stolen_seed`), which exposes the runs with that salt only. Not covered: a leaf
  opened to some but not to others, and, in layer 3, whose
  guest sorts private leaves by a salted hash, how a leaf's place changes with its name
  (two runs are `Sealed` only if their leaves have the same places; that places show
  nothing is A3).
- **Lean's axiom sets.** That an environment records the axioms its declarations really use
  is A6 in `docs/protocol.md`; no theorem here needs it or says that a shown axiom set is
  the right one, only that it holds allowed axioms.
- **Roots that are not environments.** A guest cannot tell whether `env_root` is a correct
  environment, so its checks against any other root show nothing (`Params.GoodEnv`). A
  receipt over such a root claims nothing (`claims`), and no verifier accepts it (A6).
- **The rest.** `note`; time and list expiry (`not_after`); revocation of owner keys.

## What else is trusted

From StrandsLean (pinned in `lakefile.toml`), the definitions used in the statements:
`Node`, `SignedTerm` (`⊕`, `⊖`), `Node.unsTerm`, `Bundle`, `StrandspaceBundle` (`IsBundle`
and `BundleInSS`) and `TermSig`. Their lemmas are used only in proofs.

## What the model found

The model found three protocol bugs: the guest did not close environment and dependency
openings (a private `Real.pi` changed what the environment's `Real.sin` meant to the
kernels); names could be captured across dependencies (`A`'s `L : d = 0` read with `B`'s
`x`); and closure did not tell environment names from a dependency's own (`A`'s own
`Real.pi`). Stating `openings_show_one_part` showed that a run's salt must be fresh.
Independent reviews found the rest:

1. built-in names (K3), names defined by inductive blocks, diamonds, per-leaf salts, the
   axiom rule, K6/A7 as kernels actually behave, statement-only openings (which needed
   closed environments in A6);
2. blocks modelled as separate names (a type opened from one dependency, its constructor
   from another), a leaf `origin` nothing could check, statement forms without their
   kind, private leaves committing a hash of each proof, A7 without K4, trust lists
   without statuses or versions, and format gaps (unversioned CE, `env_root` without
   sizes, paths and absence proofs without bytes or proofs);
3. a statement-only environment opening bound only through its header (now the header
   bytes are what is hashed and given); a citer publishing a dependency's theorems with
   no declaration of its own; cones worded without constructor types and opaque values;
   environments vouching for unsafe declarations; built-in names per kernel in the spec
   but per image in the model; `ax(d)` that left out `d`;
4. a statement form given as a user declaration, which a kernel takes as an axiom (now
   `userKinds` refuses it and `ax(d)` counts it: the model's `isAxiom` covers it, which
   is why the model could not see it); CE laws that degenerate instances met (a
   statement form holding the proof, `refs` always empty: now `thm_any_proof`, and
   `refs` fixed as the draft's `Decl.refs`, normative); a consent claim a wrapper `def w := L` defeated (restated: a cite
   approval lets the citer publish what it was given); a verifier display that notation
   could fool (now normative); and gaps in the formats (canonical values, the trust
   lists' signatures, the verifier's and the citer's inputs);
5. a verifier configuration and lists that A6 rules out but the algorithm accepted (a
   threshold of `0` (the threshold has gone since), an empty policy, an image listed twice: now `configOK` and
   `listsOK`); lists used at their `not_after`; `refs` still free in the CE laws (fifth
   review: now fixed as the draft's, normative); rules not versioned with `ce1`; nested
   environment blocks without the names the guest cannot compute;
6. an incomplete list of a nested block's auxiliary names hiding axioms (the model gives
   the guest and the kernels the same names, so it cannot show this: the bytes are not
   linked to it yet); no `env_require` in layer 3; lists of two formats with no rule
   against falling back.

Linking the bytes to layer 2 (`Link/`) found two more: layer 2's trees were
right-leaning lists while the bytes are RFC 9162's, so layer-2 roots were not the bytes'
roots; and the environment leaf did not commit the names a declaration defines, so the
guest's names for a nested block were the prover's word (the sixth review's finding).
The leaf now commits `names_hash(d)`, and `nestedNames` is gone.

The seventh review found that every theorem stated "unless SHA-256 has a collision" was
vacuous: a function from unbounded bytes to 32 bytes always has one, by pigeonhole. Each
now names the colliding inputs (`CollisionIn`), and the link of the trees, which assumed
a hash homomorphism no hash has, now states that both roots fold the same tree. It also
found the fail-closed `axiomsOK` only in the spec (now in layers 2 and 3), `assumed` and
`names` underconstrained by the CE laws (`assumed` now normative, `names_key` a law),
and over-claims in this README.

Comparing the spec, rewritten in ASD-STE100, with the model found that the model had no
notion of safety: `envOpened` and `userKinds` refused unsafe and partial declarations in
the spec only, and the model's A6 made every environment declaration with allowed axioms
hold, safe or not (stronger than the spec's). Now `Decl.safe`, A6 and A7 are for safe
declarations only, and each safety check has an attack (`envSafe_needed`,
`userSafe_needed`). It also found `openedOnRoot` worded in the spec so that an opening
from no dependency passed (the model always required one).

Replacing `k`-of-`n` list signers with one Margin list key, pinned entries and
`--recheck`, its review found that a pinned `accepted` entry beat Margin's `revoked`
(now a revocation in any list, signed or not, refuses), and that an image could have
two trusted entries (now a pinned entry replaces the manifest's). It also found holes
the model cannot see, now in the spec: `--recheck` rebuilt from sources the receipt's
author chose (commits, toolchain, any package revision), took its kernel policy from
unsigned lists, and trusted a package build that can skip Lean's kernel (now the
verifier release names the sources, and Lean's kernel checks the export again); and
pairs of a pinned and another entry that nobody tested for nested blocks.

Stating soundness against abstract kernels, with statements read in their environment,
showed that K6 (kernels resolve names) is not needed: the guest's own checks give the
name resolution the proofs used it for. The fail-closed part of `axiomsOK` (every name a
declaration mentions resolves) is now load-bearing, not defence in depth.

The next independent review found that A6 covered every list Margin ever signed, so one
revocation made it false for good (now only the lists the verifier still accepts, and
`recent` is needed); that zero knowledge and hiding covered only a swapped proof term and
one leaf under an unchanged name (now everything the receipt does not show, and any set of
leaves); that P1 did not state what its text said (now it does); and, what the model
cannot see, that private leaves sorted by an unsalted name hash showed between which
opened names a hidden one lies (now sorted by a salted hash).

## Build

```
lake exe cache get   # Mathlib build cache
lake build
lake env lean Axioms.lean
```

Lean `v4.36.0`, Mathlib `v4.36.0`.
