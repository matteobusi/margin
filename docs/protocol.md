# Protocol (draft for DESIGN.md v2)

Status: draft, 2026-12-14. Not implemented. It replaces journal version 3 and the module
journal `MOD1` with one journal, version 4.

## Scope

This section defines the parties, the messages, the journal, and the properties that the
protocol must have. It is the basis of the symbolic model (`spec/lean/`, planned).

Not in scope yet:

- trust-list publication, signatures and revocation (the verifier's lists `L` are trusted);
- the registry, challenge pages, and any other step with state or freshness;
- secrecy against the machines that the prover uses (their own computer, their cluster);
- public reuse: other owners building on published module receipts (libraries without
  code). It needs its own design session. Until then, module interfaces are private.

## Parties

| Party | Has | Trusted for |
|---|---|---|
| Owner | an ML-DSA-87 key pair `(sk, pk)`; `owner = SHA-256("ce1/owner/ml-dsa-87" ‖ pk)` | nothing (may be malicious) |
| Prover | a development `D` (private), the receipts of the modules it uses | nothing for soundness; secrecy of `D` is its own business |
| Guest `I` | nothing; runs on any input | correctness of its code (Phase 2 of the roadmap) |
| Verifier | trust lists `L = (checkers, envs)` | its own code and `L` |
| Attacker | every public receipt, interface and claim; its own keys | — |

The owner and the prover are usually the same person. They are different when the
prover is a cluster that the owner pays.

The guest is a party that anybody can call. A receipt for image `I` and journal `J`
exists only if a run of guest `I` produced `J` (assumption A1). So the attacker can make
receipts, but only for journals that the guest accepts.

## Messages

### Run

One run of guest `I` checks one module.

Private input `w`:

- `env_root`, and openings of environment declarations with one Merkle multi-proof;
- the receipts of the assumed modules (`deps`), with openings against their interface roots;
- the user declarations of the module, in dependency order;
- approvals, each `(pk, sig)` with `sig = ML-DSA-87.sign(sk, "ce1/run/v1" ‖ SHA-256(J))`:
  - in a final run (`public`), the owner's approval of this run's `J`;
  - for each dependency whose owner is not this run's `owner`, that owner's approval of
    `J_dep`;
- `kernels`: the kernels to run, a non-empty subset of the kernels in image `I`;
- `exports`: the names that the module exports;
- `public`: whether the interface is published (a final run) or private (a module run);
- in a module run, `salt`: 32 random bytes, chosen by the owner and kept with the module;
- in a final run, one absence proof against `env_root` for each leaf (below).

The guest:

1. checks the environment openings against `env_root`, and that every name they mention
   is an environment opening;
2. for each dependency: verifies its receipt (`env::verify(self_id, J_dep)`), requires
   `J_dep.self_id = self_id`, `J_dep.env_root = env_root` and `J_dep.public = false`
   (until public reuse is designed), and checks the openings
   against `J_dep.iface_root`; then checks that the openings are closed, each within its
   dependency ("Closure across runs", below);
3. type-checks every user declaration, in order, with **each** kernel in `kernels`; it
   fails if any kernel refuses;
4. rejects the module if **any** user declaration uses a forbidden constant (`sorryAx`,
   `Lean.ofReduceBool`, `Lean.trustCompiler`), and applies the axiom policy to every
   exported declaration;
5. builds the interface: the cone of `exports` (rules below), and its root. In a final
   run it checks, for each leaf, that its name is absent from `env_root`; in a module run
   it adds the salt leaf;
6. builds `J` (next section), with `J.kernels = kernels ∩ ⋂ J_dep.kernels` over the
   dependencies; it fails if `J.kernels` is empty (no policy could accept the receipt);
7. checks the approvals **where the owner changes**: in a final run, the owner's approval
   of `J`; in every run, for each dependency `d` with `d.owner ≠ owner`, an approval of
   `J_d` by the key behind `d.owner` (`SHA-256` of the public key against the owner hash,
   then the signature). A module run whose dependencies all have its own owner checks
   no signature;
8. commits `J`.

### Journal, version 4

One journal for all receipts. A "final" receipt is a module whose exports are the claimed
theorems.

| Field | Meaning |
|---|---|
| `version` | `4` |
| `self_id` | image ID that this run required of its dependencies. The verifier requires it to equal the image of the receipt. Never zero. |
| `kernels` | sorted set of the kernels that accepted **every** run in the tree: the kernels this run used, intersected with `J_dep.kernels` of each dependency. Each entry is a kernel ID (below). |
| `env_root` | root of the environment |
| `owner` | hash of the owner's public key. Never zero (anonymous: a fresh key). |
| `uses` | sorted set, no duplicates, of `(iface_root, module, owner)`: one entry for each module in the tree whose owner is not `owner` ("uses X by Y"). The guest computes it as the union, over the dependencies `d`, of `d.uses` and (if `d.owner ≠ owner`) `d` itself, minus the entries whose owner is `owner`. Modules of the same owner are not listed: their count stays private. |
| `module` | Lean module name (informational) |
| `public` | whether the interface is published (final run) or private (module run) |
| `note` | optional text from the owner; public, and covered by the approval. Verifiers show it as the owner's plain text (escaped), never as Margin's text |
| `iface_root`, `iface_size` | Merkle root and size of the interface |

The interface leaves are not in the journal. For a public interface they are published
with the receipt, as one bundle, and the verifier checks them against `iface_root`. A
private interface is known only to the owner, who opens it in later runs.

### Kernel IDs

A kernel ID names exactly the code that checked the development:

| Part | Example |
|---|---|
| `name` | `nanoda`, `con-ron` |
| `version` | the upstream release, for example `0.4.33` |
| `source` | the upstream git commit the image was built from (20 bytes) |
| `patches` | `SHA-256` of Margin's patches to that source, zeros if none |
| `config` | `SHA-256` of the kernel's configuration in the image (for nanoda: its JSON configuration, with `unsafe_permit_all_axioms` and the literal extensions) |

The text form is `name@source+patches+config`. The code that connects Margin to the
kernel (the adapter) is not part of the kernel ID: it is part of the image, and a bug in
it is handled by revoking the image.

The guest writes the kernel IDs from constants compiled into the image. The image ID
binds the code, so the IDs are as trustworthy as the image (A4). `L.checkers` lists, for
each image, the kernel IDs it contains.

With IDs in the journal, a verifier can stop trusting one kernel version (after a
soundness bug) without revoking the image: receipts that another trusted kernel also
checked stay valid.

### Interface

The interface is the **cone** of `exports`: follow references from the exported
declarations, transitively, **through the dependencies**, and stop only at the
environment.

- Theorems: the statement only.
- Definitions, opaque constants, inductive blocks: in full. Their values fix what the
  statements mean.
- Each leaf carries the axiom set of its declaration and its **origin**: this module, or
  the index of the module in `uses` that it comes from. Modules of the same owner all
  count as "this module", so their number stays private.

What dependents use and what readers see is the same thing. A declaration that is not in
the cone stays private: dependents cannot use it.

**Dependencies in the cone.** A declaration of a dependency that is in the cone must be
opened in full if it is a definition, an opaque constant or an inductive block. A
definition opened only as a statement would be an axiom whose meaning nobody sees; the
guest rejects it. Theorems of dependencies may be opened as statements.

**Closure.** The guest guarantees that the cone is closed: every name that a leaf
mentions and that is not itself a leaf is a declaration of the environment. The verifier
cannot check this without environment data; it gets all `iface_size` leaves and relies on
the guest for the rest. A reader can therefore read every name in a statement as either
a published leaf or an environment declaration, whose meaning `L.envs` vouches for.

**Closure across runs.** Names are unique within a run, not across runs: two dependencies
can each declare an `x`. So a leaf of a private interface also carries `env_refs`: which
of the names it mentions the module's run read in the environment (its other names are
leaves of the same interface, by closure). In a run that opens it, every name it
mentions must be opened too: from the environment if it is in `env_refs`, otherwise from
the same dependency. Every name then means, in the run, what it meant in the run that
checked the declaration. Without this, a run could open dependency `A`'s `d := x` and
`L : d = 0` with dependency `B`'s `x := 1`; the kernels, which trust openings, would
accept `False` from `L`. Without `env_refs`, the run could open `A`'s `d := Real.pi`, where
`A` declared its own `Real.pi := 0`, with the environment's `Real.pi`. A declaration in the
interfaces of two dependencies (a diamond) is opened once, with an audit path in each;
its leaves are equal, so it reads alike in both.

**No shadowing.** In a final run, the guest proves for each leaf that its name is absent
from `env_root`: the environment tree is sorted by name hash, so an absence proof is the
two adjacent leaves and their paths. A published name therefore never also names an
environment declaration: a user's own `Real.pi` is refused. Names of dependencies that
are not opened need no proof: they are not in the cone, so they change the meaning of
nothing that is shown.

**Consent.** An owner who approves `J_d` for another owner allows that owner to publish
the definitions of `d` that its statements mention (never the proofs). A theorem about a
definition cannot be stated without the definition.

Theorem entries depend on whether the interface is public:

| Interface | Theorem entry | Opened by |
|---|---|---|
| private (module run) | commits to the full declaration, as in version 3: `SHA-256(0x00 ‖ name ‖ H(header) ‖ H(full) ‖ axioms)` | the owner's later runs, in full or as a statement |
| public (final run) | proof-free: `SHA-256(tag ‖ name ‖ header ‖ axioms ‖ origin)` | nobody: nothing builds on a final receipt |

Private entries must allow full openings: kernels such as con-ron accept no axioms, so a
theorem of a dependency cannot be given to them as a statement. Public entries depend
only on the statement: every proof of the same statement gives the same entry, so a
published entry shows nothing about the proof and cannot link two receipts.

**Salt.** A private interface has one more leaf, `SHA-256(0x02 ‖ salt)`. Without it,
`iface_root` is a function of the proofs, and it is published in the `uses` of other
owners' final journals: anyone who can guess the module could confirm the guess. The salt
leaf is one more sibling hash in a dependent's audit paths and does not change full
openings. Public interfaces have no salt: their entries do not depend on proofs.

Definitions are in full in both cases: their values are public in a public interface.

### Verification

`V(L, receipt, leaves)` accepts `J` if and only if:

1. the receipt is succinct and verifies against an image `I` in `L.checkers`;
2. `J.public = true` (a module receipt is never accepted on its own);
3. `J.self_id = I`;
4. every kernel ID in `J.kernels` is listed for `I` in `L.checkers`;
5. `J.kernels` satisfies the verifier's **kernel policy**;
6. `J.env_root` is in `L.envs`;
7. `leaves` are all the `J.iface_size` leaves of `J.iface_root` (closure and absence from
   the environment are guaranteed by the guest, step 5).

The kernel policy is the verifier's choice: an allow-list of exact kernel IDs, as
clauses that must all hold (`docs/trust-lists-v2.md`). For example "nanoda at commit `A`",
or "nanoda at `A`, and con-ron at `B` or `C`". The default policy is part of the signed
trust lists. The two-kernel rule of the roadmap (Phase 1) is a policy with two clauses.

### Authorship

The approval in step 7 shows that the owner approved `J`. There is no separate
authorship claim (journal version 3 had one).

Approvals are checked only where the owner changes, because each check costs about
13.6 M cycles (spike, 2026-12-14: 11.1 M to decode the public key, 2.4 M to verify),
which is many times a small module run. One check per build, plus one per module of
another owner. P2 still holds:

- a module that names another owner reaches `uses` only through a run that checked that
  owner's approval of it;
- a final receipt names its owner only if the owner approved its `J`. That approval
  covers the owner's own modules too: the guest checked each of them, and the owner
  approves the result.

**Limits.**

- An approval never expires, and an owner key cannot be revoked yet. Both need state (a
  registry); they wait for the stateful design.
- An approval of `J_d` works for anyone who holds `J_d`, its receipt and the openings
  they need: it is how a module is cited. An owner who gives these to one person
  cannot stop that person from passing them on.
- An owner who reuses a module across builds with different keys (for example a fresh
  key per build, for anonymity) makes it a module of another owner: it appears in `uses`
  and links the builds.
- A dependent of another owner receives the openings it needs, and con-ron needs full
  openings: proofs then go to that owner. Proofs stay with the owners who share them.

**Signing domains.** Every signature carries a domain prefix that no other kind of
signature uses: `ce1/run/v1` for approvals, `ce1/lists/v2` for trust lists. List signers
use keys that are not owner keys.

## Versioning

Rule: **every trusted component has an exact ID** (a content hash or a git commit, never
a name or a floating version), recorded in a machine-readable field where the verifier
decides whether to trust it. A verifier's policy can then accept or refuse any exact
version, as time passes, without revoking anything else.

| Component | Exact ID | Recorded in |
|---|---|---|
| Guest (Margin's checker code) | Margin release and git commit; the image ID | `L.checkers` entry |
| Kernels | kernel IDs (name, version, source commit, patch hash, configuration hash) | journal `kernels`; `L.checkers` entry |
| Guest dependencies and runtime | `SHA-256` of the guest's `Cargo.lock`; `risc0-zkvm` version | `L.checkers` entry |
| Guest toolchain | RISC Zero Rust toolchain version; digest of the build Docker image | `L.checkers` entry |
| Proof system | RISC Zero version; recursion control root | `L.checkers` entry; the verifier |
| Environment | `env_root`; Lean version and githash; exporter name, version and commit; Lake packages and their commits, `lake-manifest.json` hash; the kernels that checked it (`checked_by`); the Margin commit that computed the axiom sets; `env_root` format version | `L.envs` entry |
| Verifier | release, git commit, signed checksums | release signatures; printed by the verifier |
| Trust lists | sequence number; expiry date (`not_after`); `SHA-256` of the list file; signer keys | the list file and its signatures |
| Formal proofs (Phase 2) | commit of `spec/lean` and of the proofs | `L.checkers` entry |

The journal carries only what the guest itself can attest (the kernel IDs, compiled into
the image). Everything else is fixed by the image ID or by `env_root`, and the trust lists
describe it. Today most of this is free text in the lists' `name` field; it becomes
structured fields (`spec/trust-lists.md`).

## What a receipt guarantees today

The design allows several kernels; the default today is one. With the default policy, an
accepted receipt means:

- **nanoda** (not formally verified) accepted the user's declarations. con-ron is in the
  image, but its cost is too high for the default (`docs/kernels.md`);
- **Lean's C++ kernel** checked the environment when it was exported
  (`checked_by` in `L.envs`); no kernel in the guest re-checks it;
- **Margin's own code** (not yet formally verified) applied the axiom policy and the
  forbidden constants, and built the interface; nanoda itself runs with
  `unsafe_permit_all_axioms`.

The goal stays two independent kernels (roadmap Phase 1); the default policy changes when
con-ron's cost allows it.

## Assumptions

| # | Assumption |
|---|---|
| A1 | RISC Zero succinct receipts are perfect: a receipt for `(I, J)` exists only if some run of `I` produced `J` (knowledge soundness), and it shows nothing except `J` (zero knowledge). |
| A2 | SHA-256 is an injective free function: no collisions, no inversion. |
| A3 | ML-DSA-87 is unforgeable: only the holder of `sk` can make a signature that verifies with `pk`. |
| A4 | `L` is correct: each image in `L.checkers` is the reproducible build of the published guest with the kernels it lists, and each root in `L.envs` is a correct environment. |
| A5 | The guest is correct (lemma from Phase 2): if a run of `I` produces `J`, steps 1–8 hold for its input. |

There is no probability in the model. The real bounds (about 98 bits for RISC Zero, the
security of SHA-256 and ML-DSA-87) are outside it.

## Properties

"K accepts" is the end of the guarantee: the soundness of each kernel is not part of it.

**P1 Soundness.** For every attacker: if `V(L, receipt, leaves)` accepts `J`, there is a
tree of runs of image `J.self_id` over `J.env_root`, with `J` at the root, such that:

- **for each kernel `K` in `J.kernels`**, `K` accepts the declarations of each run, over
  the environment and the interfaces of its dependencies;
- each theorem leaf `n : T` is a theorem of type `T` that these kernels accepted, and each
  definition leaf is the definition that they accepted;
- the leaves form a closed cone: every name a leaf mentions is a leaf or an environment
  declaration, and no leaf names an environment declaration; so the leaves and the
  environment fix the meaning of every statement;
- the axioms of each leaf are a subset of `{propext, Quot.sound, Classical.choice}` and
  equal its recorded set.

**P2 Approval.** If `V` accepts `J`, the holder of the key behind `J.owner` signed the
approval of `J`. For each `(X, m, Y)` in `J.uses`, the holder of the key behind `Y`
approved a run whose interface root is `X`, and the tree uses that run. Nobody can be
added to `owner` or `uses` without their signature, and no module of another owner in the
tree can be removed from `uses`.

**P3 Zero knowledge.** For an honest prover, two developments that give the same `J` and
the same leaves give receipts that the attacker cannot tell apart. What a final receipt
and its bundle show:

- the public leaves: theorem statements, and definitions in full. A definition's body can
  contain proof terms (structure fields that are proofs, `decreasing_by` proofs,
  subtype values), and these are shown;
- each leaf's axiom set: it shows, for example, whether a theorem's proof used
  `Classical.choice`;
- `iface_size`, `owner`, `uses` (with the module names of other owners), `kernels`,
  `note`, `env_root`, the image ID, `module`.

Nothing else about the development. Public theorem entries do not depend on proofs. The
receipt does not show the cycle or segment count: in RISC Zero 3.1 the claim of a
succinct receipt has no such field, its post-state is fixed (`pc 0`, zero root), and the
seal has a fixed size.

**P4 Composition.** If the receipts of the dependencies satisfy P1 and P2, the receipt of
a run over them does too. P1 and P2 follow by induction on the tree.

## Model

A strand space in Lean, on top of
[StrandsLean](https://github.com/matteobusi/strandslean) (a Lean 4 port of StrandsRocq).
It is on branch `model/strands`, in `model/`.

To audit it, read `model/MarginModel/Protocol.lean` (every definition, no proofs), then
`model/MarginModel/Properties.lean` (every property, its full statement, checked against
the proofs); `model/README.md` explains the rest.

**Messages.** Data (hash values, names, image IDs), journals, trust lists, secret atoms
(the proofs a prover keeps), signing keys, signatures, pairs, and receipts `zk i j`:
"image `i` committed journal `j`". The subterms of `zk i j` are `j` and its subterms,
never the witness. This is how the model states zero knowledge (A1).

**Declarations.** Each declaration has a name, a statement, a body, and the names its
statement and its body mention. Its meaning (`meaning`) is its statement, plus its body
if it is a definition and the body is known; a definition opened only as a statement is
an unknown constant. An environment maps names to declarations (`envDecl`).

**Statements.** Statements are syntax, which the protocol reads only for the names they
mention. What they mean is a parameter: a semantics `S` gives, for each way of reading
names, a `Prop` for each entry. A run reads a name as its kernels do (the first
declaration of that name in its scope); a reader, as the environment's declaration or a
published leaf. The one constraint besides A7 is A8 (meaning is local): whether an entry
holds depends only on what the names it reaches mean, as in Lean. `Sanity/` has one
semantics, evaluated equations over numbers, names and sums (`False` is `0 = 1`), in
which A8 is proved; the attacks use it.

**Hash.** Interface trees have three kinds of leaf (public entry, private declaration,
salt) and are hashed with domain separation; the hash is injective with disjoint ranges:
this is A2. An audit path that takes a leaf to a root proves that the leaf is in the
tree (`climb_sound`).

**Guest.** Any image commits bytes; the attacker can run images of its own. An image in
`Good` (a build of Margin's guest) commits only `out P inp` for an input `inp` that passes
its checks. Each check of "Run" is one constructor of `Check` (18 of them), so the model
can drop one at a time. `uses` is filtered (no modules of the run's owner) and has no
duplicates. Kernel acceptance (`Accepts`) and the axiom policy (`AxOK`) stay abstract.

**Kernels.** Two assumptions, as hypotheses of the properties that need them:

- A6 (kernels resolve names): a kernel accepts only a well-scoped context, in which every
  declaration mentions only names declared before it, and no name twice.
- A7 (kernels are sound for `S`): reading names as the kernel does, if every declaration
  of the context holds, so does every accepted declaration that passes the axiom policy.

**Roles.**

- Attacker: the usual strand-space moves; says any data, journal or list; signs with a
  compromised key; reads journals; proves anything it has a witness for, with any image.
- Signer (owner or list signer): signs only what it decides to (`Ap`).
- Prover: gets dependency receipts from the network; keeps its proofs and approvals
  private; publishes a receipt.
- Verifier: receives signed lists and a receipt; its checks are `VAccepts`, one
  constructor of `VCheck` each.

**Results** (no `sorry`, only the standard axioms):

| Theorem | Statement in the model |
|---|---|
| `receipts_valid` (P1, P2, P4) | every receipt in a bundle is valid: a run made it, each signature in its witness by an uncompromised signer was approved, and the receipts in its witness are valid |
| `verifier_sound` | if fewer than `k` of the verifier's list signers are compromised and honest signers sign only correct lists (A4), an accepted receipt gives: a good image and environment; the owner's approval, and that of every module of another owner in `uses`; a good tree of runs for every kernel the journal lists; leaves that are exactly the final interface; and, under A6, leaves that **mean what the kernels checked**: every leaf, and every name its meaning depends on (transitively, through the environment), means the same to a reader as to the kernels, and every definition is shown with its body |
| `published_true` | for every semantics `S` satisfying A8: under A4, A6 and A7, if correct environments state only true things, every published leaf holds in `S`, read as a reader reads it; no published leaf states `False`. The proof carries each opened theorem from the run that checked it to the run that opens it: they read every name it depends on alike, by `openedClosed` |
| `public_entries_proof_free` | theorems mean their statement: public entries carry no proof |
| `proofs_not_transmitted` | the proofs a prover keeps are never sent. This is weaker than P3: it follows from the roles and says nothing about what commitments reveal; P3 (indistinguishability) is not proved |

**Each check is needed.** `Sanity/` has an honest execution that satisfies every
hypothesis, and, for each check the properties use, an attack without it: an execution
in which a published leaf states `False` or an owner never approved, or a final run whose
leaves do not mean what the kernels checked. `model/README.md` lists them. The exception
is `openedDefsFull` (dependency definitions opened in full, as "Dependencies in the cone"
requires): the proofs need it, but a definition opened as a statement is only an unknown
constant to the kernels, and no attack follows. Seven checks are not needed
(`Properties.…_needed_only`): `depsPrivate`, `exportsIn`, `coneEnv`, `defsInFull`
(implied by `openedDefsFull`), `namesUnique` and, in the verifier, `kernelsListed` and
`recent` (the model has no time).

**Findings.**

- **A6 did not hold.** Step 1 added environment openings without checking that the
  names they mention are opened too, and so did step 2 for dependency openings; the
  nanoda adapter trusts openings. A module could declare a private `Real.pi` and open
  `Real.sin` without `Real.pi`: the kernels read `Real.sin` with the module's `Real.pi`, a
  reader with the environment's (`kernelsResolve_needed`). The same works through a
  dependency that declares `Real.pi`. Fixed on branch `fix/opened-closure`: environment
  openings must be closed within the environment, dependency openings within the
  environment and the dependencies, before any user declaration (two tests, one per
  path).
- **Capture across runs.** Names are unique within a run but not across the tree: a run
  could open dependency `A`'s `d := x` and `L : d = 0` with dependency `B`'s `x := 1`,
  pass every check, and publish `False` (`openedClosed_needed`; reproduced on
  `fix/opened-closure` with the test kernel that accepts everything). The first model
  missed it: its statements were numbers, true or not whatever their names meant. With
  structured statements it is an attack in the model, and the fix is "Closure across
  runs". The obvious fix, without `env_refs` (every name an opened declaration mentions is
  an environment opening or opened from the same dependency), is not enough: `A` can
  declare its own `Real.pi` (`envTags_needed`). Not yet in `margin-core`: it needs the
  cone-closed interfaces of this design, whose leaves carry `env_refs`.
- `kernelsNonempty` and `imageListed` are needed only against a verifier with an empty
  policy; with a non-empty policy, the policy and `kernelsListed` refuse the same
  receipts.
- `coneEnv` and `namesUnique` are implied by A6; once A6 holds they are defence in depth.

Each proof uses the minimal-element method (Lemmas 2.6–2.8 of the strand-space paper).
P4 needs no separate induction: the minimal node with an invalid receipt is a run whose
invalid dependency is already in its witness, earlier on the same strand.

**Not yet in the model:** a semantics for Lean itself (the properties hold for any
semantics satisfying A8, but only the toy one is built; universes, inductive types,
recursors and literals are not modelled); diamonds (names are unique in a run); how
an absence proof is checked against the sorted environment tree (the model has its
result, the check `noShadowing`), leaf origins, `note`,
`env_require`, `sequence` across time (rollback), revocation, the registry, challenges.
A5, the link between the guest's checks and `margin-core`, is Phase 2: `Check` becomes
the Lean specification that the Aeneas output must refine.

## Decisions

| Decision | Why |
|---|---|
| One journal kind; a final receipt is a module with a public interface | one rule set; ready for public reuse later |
| `owner` never zero; anonymous = a fresh key per build | no special case; a key per module would show the module count |
| `uses` lists "X by Y" for modules of other owners | citation, not co-authorship; the owner's own module count stays private |
| Forbidden constants rejected in every user declaration, not only in exports | one rule for every kernel; con-ron already refuses `sorry` anywhere |
| Axiom policy on every exported declaration | one rule for libraries and final receipts; each leaf carries its axiom set |
| No separate authorship claim | the approval in the guest already binds the owner to `J` |
| Owner approval checked in the guest, where the owner changes (final run; dependencies of another owner) | nobody can be named without consent; one check per build instead of one per run |
| Dependencies: same image and same `env_root` | simple; revisit for environment receipts |
| Private interfaces commit to full declarations; public theorem entries are proof-free and unsalted | kernels without axioms (con-ron) need full openings; published entries must not depend on proofs |
| The cone goes through dependencies and stops only at the environment; dependency definitions in the cone opened in full | a statement must not depend on a definition nobody sees (review finding C1) |
| The guest guarantees that the cone is closed; the verifier checks that it has all leaves | the verifier has no environment data; the guest already holds every environment declaration it references |
| Absence proof against `env_root` for every public leaf | a published name never shadows an environment name |
| A salt leaf in every private interface | private roots are published in `uses`; without salt they confirm guesses about the proofs (review finding H4) |
| Approving `J_d` for others allows publishing the definitions of `d` that statements mention | a theorem about a definition cannot be stated without it |
| Each public leaf carries its origin (this module, or an index into `uses`) | attribution of published definitions; same-owner modules stay one origin |
| Kernel IDs include a `config` hash | a kernel's configuration (for example nanoda's axiom setting) changes what it accepts |
| The guest fails if `J.kernels` is empty | fail early instead of producing a receipt no policy accepts |
| `uses` excludes entries of the run's own owner | as specified; the model and the code follow it |
| Domain prefix on every kind of signature; list keys are not owner keys | a signature of one kind can never be read as another |
| Approvals do not expire; owner keys cannot be revoked yet | needs state; deferred to the stateful design, stated as a limit |
| "Proofs stay with the owners who share them" | cross-owner reuse with con-ron gives full proofs to the other owner |
| A section "What a receipt guarantees today" | the default policy is one unverified kernel; say so plainly (review finding H5) |
| Public reuse deferred | it needs its own design session |
| Optional `note` in the journal | replaces the note of the old authorship claim |
| One image with several kernels; the prover chooses which to run | one tree and one receipt; Merkle checks and decoding are shared |
| `kernels` in the journal, as an intersection over the tree; the verifier's policy decides | the verifier decides what to trust; distrusting a kernel needs no revocation |
| Kernel IDs with version, source commit and patch hash | trust and distrust exact kernel versions over time |
| Every trusted component has an exact ID in a structured field | trust and distrust exact versions over time |
| Symbolic model, no probability | the cryptographic bounds come from upstream |
| Model: a strand space on StrandsLean, receipts as `zk i j` without the witness as subterm | one framework now and for the stateful parts later; the proofs reuse the minimal-element method |

## Open questions

- **Environment receipts.** con-ron needs every environment declaration in full and
  re-checks it in every run, which is out of reach for large environments
  (`docs/kernels.md`). Checking an environment once, in a receipt that runs can reuse,
  needs its own design (dependencies today require the same `env_root`).

Measured: ML-DSA-87 verification in the guest, about 13.6 M cycles (see "Authorship"); a
Keccak accelerator for SHAKE may lower it.
