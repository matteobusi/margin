# Protocol (draft for DESIGN.md v2)

Status: draft, 2026-12-15. Not implemented.

This document is the specification that `margin-core` will implement, derived from the
symbolic model (`model/` on branch `model/strands`), which checks it. The current
implementation is legacy: nothing here keeps compatibility with it. Every check of the
guest and of the verifier has a name; the model has one constructor with the same name
("Model", below).

## Scope

In scope: the parties, the formats (to the byte), what the guest and the verifier check,
what the guest guarantees to the kernels, the assumptions and the properties.

Not in scope yet:

- state: the registry, revocation of owner keys, expiry of approvals, challenge pages;
- secrecy against the machines that the prover uses (their own computer, their cluster);
- public reuse: other owners building on published final receipts. It needs its own
  design session. Until then, only private (module) interfaces are opened.

## Three layers

Margin's guarantee rests on three layers, each with its own assumptions:

1. **The protocol**: formats, the guest's checks, the verifier's checks. Assumptions
   A1–A5 (cryptography, trust lists, a correct guest).
2. **The kernel contract**: what the guest guarantees about the declarations it gives a
   kernel (K1–K5), and what the kernel is trusted to do with them (A6, A7). A kernel
   bug is outside the protocol; a guest that breaks the contract is a protocol bug.
3. **Meaning**: what a statement says depends only on the declarations of the names it
   reaches (A8, A9), and listed environments are correct (A4).

## Parties

| Party | Has | Trusted for |
|---|---|---|
| Owner | an ML-DSA-87 key pair `(sk, pk)`; `owner = H_{ce1/owner/ml-dsa-87}(pk)` | nothing (may be malicious) |
| Prover | a development `D` (private), the receipts of the modules it uses | nothing for soundness; secrecy of `D` is its own business |
| Guest `I` | nothing; runs on any input | correctness of its code (A5; Phase 2 of the roadmap) |
| Verifier | trust lists `L` (signed), a kernel policy | its own code |
| Attacker | every public receipt, interface and journal; its own keys and images | — |

The owner and the prover are usually the same person. They differ when the prover is a
cluster that the owner pays. A receipt for image `I` and journal `J` exists only if a run
of `I` produced `J` (A1): the attacker can make receipts, but only for journals that the
guest accepts, or for images of its own.

## Formats

The formats are defined in Lean, in `model/MarginModel/Formats/` (branch
`model/strands`); this section describes them, and where the two differ the Lean is the
specification. `margin-core`'s encoders and parsers must refine it.

- `H` is SHA-256; `‖` is concatenation.
- `u8` is a byte; `u32` is 4 bytes, little-endian; `uvar` is unsigned LEB128, shortest
  form; `str` is the UTF-8 byte length (`uvar`), then the bytes; `list` is the count
  (`uvar`), then the elements; a 32-byte digest is its bytes.
- `CE` is the canonical encoding of Lean's names and declarations. Its bytes are fixed
  with `margin-core`, in the Aeneas phase, shaped to the implementation's types. The
  protocol fixes only what it must satisfy (`DeclForm` in `Formats/Hash.lean`):
  - encodings of names and declarations that read back one way;
  - everything a kernel checks, in the form a kernel receives it (no recursors: kernels
    generate them);
  - a statement form for `header(d)` (name, universe parameters, type) that is not the
    encoding of any full declaration;
  - `key(d)`, `header(d)` and `entry(d)` as functions of `d`.

  `Formats/Draft/CE.lean` is a non-normative CE that meets these.
- **Every hash has a domain**: `H_dom(x) = H(str(dom) ‖ x)`. Every signed message starts
  with its domain the same way. Domains are distinct strings, so hashes of different
  kinds differ unless SHA-256 collides.

Every encoding reads back one way: an encoding followed by any bytes determines the value
and the rest (`Codec.unamb`), which is what a parser of untrusted bytes needs, and what
makes hashing injective. For these formats every hash assumption of the model (A2) holds
unless SHA-256 has a collision (`Formats/Hash.lean`). `Formats/Vectors.lean` has exact
bytes for small values.

### Declarations and names

- `names(d)`: the names that declaration `d` adds to an environment: its name; for an
  inductive block, every type, constructor and recursor. `key(d)` is the first of them.
  Every rule about names below is about every name in `names(d)`; `key(d)` only orders
  and identifies leaves. A declaration *defines* `n` if `n ∈ names(d)`.
- `refs(d)`: the names that `d` mentions, in its type, value and proof.
- `header(d)`: the statement form of `d` (name, universe parameters, type) if `d` is a
  theorem, a safe definition or a safe opaque constant; otherwise `d` itself.
- `ax(d)`: the axioms that `d` depends on, transitively, through types, values and
  proofs, and `d` itself if it is an axiom. Sorted by `Name` order, no duplicates.
- `name_hash(n) = H_{ce1/name}(CE(n))`, `decl_hash(d) = H_{ce1/decl}(CE(d))`,
  `axioms_hash(A) = H_{ce1/axioms}(CE(A))`.

### Environment root

Two Merkle trees, shaped as in RFC 9162 (§2.1.1: `n ≥ 2` leaves split at the largest
power of two below `n`), with interior nodes `H_{ce1/node}(l ‖ r)`, the root of no leaves
`H_{ce1/empty}()`, and the root of one leaf its hash:

- the **declaration tree**, one leaf per declaration, sorted by `name_hash(key(d))`:
  `H_{ce1/leaf/env-decl}(name_hash(key(d)) ‖ decl_hash(header(d)) ‖ decl_hash(d) ‖ axioms_hash(ax(d)))`;
- the **name tree**, one leaf per name `n` in `names(d)` of every declaration, sorted by
  `name_hash(n)`, strictly increasing: `H_{ce1/leaf/env-name}(name_hash(n) ‖ name_hash(key(d)))`.

`env_root = H_{ce1/env-root}(decl_root ‖ name_root)`. The name tree lets the guest prove that a
name is **not** defined by the environment, constructors and recursors included.

**Absence proof** of name `n` against `env_root`: `decl_root`, and two adjacent leaves of
the name tree (indices `i`, `i + 1`) with their paths, such that
`h_i < name_hash(n) < h_{i+1}`; or the first leaf alone if `name_hash(n) < h_0`, or the
last alone if it is greater than the last. Paths fix the indices, so adjacency is checked.

### Openings

- An **environment opening** is a declaration of the declaration tree, full or
  statement-only (`header(d)` and `decl_hash(d)`), with its `ax(d)`. One multi-proof
  covers all of them.
- A **dependency opening** is a declaration of a dependency's interface, with its
  `ax(d)`, its leaf salt and its audit path, for each dependency it is opened from (see
  "Diamonds"). A theorem is opened statement-only (`header(d)` and `decl_hash(d)`), any
  other declaration in full: proofs never leave their owner.

### Interface leaves

A **private** interface (module run) has one leaf per declaration of its cone, in the
order of the run's declarations:

```
s_i     = H_{ce1/leaf-salt}(salt ‖ u32 i)
leaf_i  = H_{ce1/leaf/private}(s_i ‖ name_hash(key(d)) ‖ decl_hash(header(d)) ‖ decl_hash(d) ‖ axioms_hash(ax(d)))
```

`salt` is 32 random bytes chosen by the owner, **fresh for each module run**, and kept
with that run's journal (to open its leaves later). An opening shows `s_i`, never
`salt`. Each leaf is salted, so the hashes of unopened leaves on an audit path confirm
no guess about them. A salt reused across runs gives leaf `i` of a later run the salt of
leaf `i` of an earlier one: whoever had that opening could confirm guesses about the new
leaf.

A **public** interface (final run) has one leaf per declaration of its cone, sorted by
`name_hash(key(d))`, strictly increasing:

```
entry(d) = header(d) if d is a theorem, else d
leaf     = H_{ce1/leaf/public}(name_hash(key(d)) ‖ decl_hash(entry(d)) ‖ axioms_hash(ax(d)) ‖ u32 origin)
```

`origin` is `0` for this owner's modules, `j + 1` for the module at index `j` of `uses`.
A public leaf depends on a theorem's statement, never on its proof. It is not salted:
the leaves are published.

### Journal

`CE(J)` (what the receipt commits) is the magic `"MJ1"`, then the fields in this order
(`Formats/Journal.lean`). Sorted lists are sorted by their elements' encodings, as
bytes:

| Field | Encoding | Meaning |
|---|---|---|
| `self_id` | 32 bytes | image this run required of its dependencies; the verifier requires it to be the receipt's image. Never zero |
| `kernels` | `list` of kernel IDs, sorted, no duplicates | the kernels that accepted every run of the tree |
| `env_root` | 32 bytes | the environment |
| `owner` | 32 bytes | hash of the owner's public key; never zero (anonymous: a fresh key) |
| `uses` | `list` of `(32 bytes, str, 32 bytes)`, sorted, no duplicates | `(iface_root, module, owner)` of each module in the tree whose owner is not `owner` |
| `module` | `str` | Lean module name (informational) |
| `public` | `u8` (0 or 1) | final run (published interface) or module run |
| `note` | `str` | text from the owner, public, covered by the approval; empty if none |
| `iface_root` | 32 bytes | root of the interface |
| `iface_size` | `uvar` | number of leaves |

`uses` is the union, over the dependencies `d`, of `d.uses` and (if
`d.owner ≠ owner`) `(d.iface_root, d.module, d.owner)`, minus the entries whose owner is
`owner`. Modules of the same owner are not listed: their count stays private.

A **kernel ID** is `(name: str, version: str, source: 20 bytes, patches: 32 bytes,
config: 32 bytes)`, encoded in that order: the upstream name, release and git commit, `H` of Margin's patches
(zeros if none), and `H` of the kernel's configuration in the image (for nanoda: its
JSON configuration and its list of built-in names, K3). Its text form is
`name@source+patches+config`. The adapter that connects the guest to a kernel is part of
the image, not of the kernel ID.

### Approvals

An approval of journal `J` for a purpose is `(pk, sig)` with
`sig = ML-DSA-87.sign(sk, str(domain) ‖ journal_hash(J))` (FIPS 204, pure, empty
context), with `journal_hash(J) = H_{ce1/journal}(CE(J))`, and `H_{ce1/owner/ml-dsa-87}(pk)`
(`pk`: 2592 bytes) must equal the owner it is checked against. There are two
purposes, each its own domain:

- `"ce1/publish/v1"`: the owner publishes a final `J` (`finalApproval`);
- `"ce1/cite/v1"`: the owner lets another owner build on a module `J`
  (`depApprovals`).

The journal's `public` field already tells the two apart; the domain makes the purpose
part of what the owner signs, so that an approval for one purpose is never accepted for
the other, even by a guest that misreads `public`, and a signing tool can show the owner
which one it is signing. Trust lists use `ce1/lists/v2`; list keys are never owner
keys.

## Run

One run of guest `I` checks one module.

**Private input:**

- `env_root`; environment openings, with one multi-proof; absence proofs;
- the receipts of the dependencies (`deps`) and the dependency openings;
- the user declarations of the module, in dependency order;
- `kernels`: the kernels to run, by kernel ID;
- `exports`; `public`; `owner`; `note`; in a module run, `salt`;
- approvals: in a final run, the owner's approval of this run's `J`; for each dependency
  whose owner is not `owner`, that owner's approval of `J_dep`.

**Checks.** The guest commits `J` only if every check holds. Each name is a constructor
of `Check` in the model.

1. Environment.
   - `envOpened`: every environment opening is on `env_root`.
   - `envClosed`: the environment openings are in dependency order: each mentions only
     names defined by earlier openings, or by itself.
2. Dependencies.
   - `depReceipts`: the receipt of each dependency verifies
     (`env::verify(self_id, J_dep)`).
   - `depsSameImage`: `J_dep.self_id = self_id`.
   - `depsSameEnv`: `J_dep.env_root = env_root`.
   - `depsPrivate`: `J_dep.public = false` (until public reuse is designed).
   - `openedOnRoot`: each dependency opening is a leaf of each dependency it is opened
     from, all with the same declaration and `ax(d)`.
   - `openedClosed`: the dependency openings are in dependency order, and, for each
     opening `o` and each dependency `D` it is opened from, every name in `refs(o)` (of
     what is opened: statement-only openings mention only their statement) is defined by
     an environment opening, by `o` itself, or by an earlier opening also opened from
     `D`.
3. Names.
   - `fresh`: every name in `names(d)` of every user declaration has an absence proof
     against `env_root`.
   - `notReserved`: no name in `names(d)` of a user declaration is a built-in name of any
     kernel in `kernels` (K3).
   - `namesUnique`: the names in `names(d)` of all environment openings, dependency
     openings and user declarations, taken together, have no repetition.
4. Declarations.
   - `userKinds`: every user declaration is a definition, a theorem, an opaque constant
     or an inductive block, and is safe: no axioms, `Quot`, `unsafe` or `partial`
     declarations.
5. Kernels.
   - `kernelsInImage`: every kernel in `kernels` is compiled into the image.
   - `kernelsAccept`: each kernel in `kernels` accepts every user declaration, in order,
     after the environment openings and the dependency openings.
6. Axioms.
   - `axiomsOK`: for every user declaration `d`, the guest computes `ax(d)` from the
     `ax` of the declarations it mentions, and requires `ax(d) ⊆ Ax`, the image's
     allowed axioms (`propext`, `Quot.sound`, `Classical.choice`). `sorryAx`,
     `Lean.ofReduceBool`, `Lean.ofReduceNat` and `Lean.trustCompiler` are axioms outside
     `Ax`: no other forbidden list is needed.
7. Interface. The interface is the cone of `exports` ("Interface", below).
   - `exportsIn`: every export is in the interface.
   - `ifaceInPool`: every interface declaration is a user declaration or a dependency
     opening.
   - `coneClosed`: for every name that an interface declaration mentions in its
     statement or, for a definition, its value, and that a declaration of the run
     defines, that declaration is in the interface.
   - `coneEnv`: every other name it mentions is defined by an environment opening.
8. Journal. `J` is built as in "Journal", with `J.kernels = kernels ∩ ⋂ J_dep.kernels`.
   - `kernelsNonempty`: `J.kernels` is not empty (fails early: no policy could accept
     the receipt).
9. Approvals, where the owner changes.
   - `depApprovals`: for each dependency `D` with `D.owner ≠ owner`, an approval of
     `J_D` by `D.owner` in the `cite` domain.
   - `finalApproval`: in a final run, an approval of `J` by `owner` in the `publish`
     domain. A module run whose
     dependencies all have its own owner checks no signature.
10. The guest commits `J`.

## Interface

The interface is the **cone** of `exports`: the exported declarations and, transitively,
the declarations they mention, through the dependencies; it stops only at the
environment.

| | Private (module run) | Public (final run) |
|---|---|---|
| follows | type, and value of definitions | type, and value of definitions |
| leaves | salted, full declarations | unsalted; theorems as statements |
| opened by | the owner's later runs, and runs of owners it approves | nobody: final receipts are not dependencies |

Both cones follow statements and definition values, never proofs: a dependent needs the
statement of a theorem, not its proof, and the definitions its statement mentions, in
full, to compute with them. A declaration that is not in the cone, such as a lemma used
only in proofs, stays private: dependents cannot use it. A module run checks its own
proofs and trusts the statements it opens, as Lean trusts imported files; the model
proves this sound (A9, P4).

**Proofs across modules.** A proof that unfolds a theorem of another module (the kernel
can unfold theorems: `decide` on a function defined by well-founded recursion does) does
not check, since the theorem is opened as its statement. Put such a proof in the same
module as the theorem it unfolds. An owner who wants one kernel to check a whole
development from the environment up (con-ron's theorem alone, with no composition
argument) checks it as one module run.

**Closure across runs.** Names are unique within a run, not across runs: two
dependencies can each declare an `x`. `openedClosed` makes every name mean, in the run,
what it meant in the run that checked the declaration: a name of an opened declaration
is either an environment name (and then it was one in the dependency's run too, since
that run proved every name it defined absent from `env_root`), or it is opened from the
same dependency. Without it, a run could open `A`'s `d := x` and `L : d = 0` with `B`'s
`x := 1`, and the kernels, which trust openings, would accept `False` from `L`.

**Diamonds.** A declaration in the interfaces of several dependencies is opened once,
with an audit path in each, and `openedClosed` holds for each of them. So everything it
mentions, transitively, is opened from each of them too: the two dependencies agree on
it. Checking closure for one of them only would let a run open `x := y` from `A` and `B`
and take `y` from `B` alone, while `A`'s `L : x = 0` was checked with `A`'s `y`.

**Consent.** An owner's `cite` approval of `J_d` lets whoever the owner gives openings to
build on `d`: open its cone (statements, and definitions in full, never proofs) and
publish the definitions of `d` that its statements mention. A theorem about a definition
cannot be stated without it. The approval does not name who may cite: the openings,
which only the owner has, decide that; whoever receives them can pass them on, with the
right to cite (see "Possible extensions").

## Verification

`V(L, receipt, leaves)` accepts `J` if and only if every check holds. Each name is a
constructor of `VCheck` in the model.

1. `signed`: the trust lists' manifest is signed by at least `k` of the verifier's `n`
   list signers.
2. `recent`: the manifest's `sequence` is at least the verifier's floor, and its
   `not_after` has not passed.
3. `receiptOK`: the receipt is succinct and verifies against image `I`, with the control
   root of `I`'s entry.
4. `imageListed`: `I` is in `L.checkers` with status `accepted` or `superseded`.
5. `isPublic`: `J.public = true`: a module receipt is never accepted on its own.
6. `selfId`: `J.self_id = I`.
7. `kernelsListed`: every kernel in `J.kernels` is listed for `I`.
8. `policy`: `J.kernels` satisfies the kernel policy: for every clause, one of its kernels
   is in `J.kernels`.
9. `envListed`: `J.env_root` is in `L.envs` with status `accepted` or `superseded`, and
   its `checked_by` satisfies the `env_require` policy.
10. `allLeaves`: `leaves` are `J.iface_size` public leaves, sorted by name hash, strictly
    increasing, whose RFC 9162 root is `J.iface_root`.

The kernel policy is the verifier's choice: an allow-list of exact kernel IDs, in
clauses that must all hold (`docs/trust-lists-v2.md`). The default policy is part of the
signed lists.

A verifier reads a name as the declaration that defines it: the environment's, or the
published leaf whose `names(d)` contains it. It shows every published leaf with its
`origin` and axiom set, and marks every name in a statement that is not an environment
name: a published definition or instance
changes what the statement means, and a reader must see that it is not the
environment's.

## Kernel contract

What the guest guarantees about what it gives each kernel: the environment openings
(E), the dependency openings (D), and the user declarations (U), in that order.

- **K1 Scope.** Every declaration mentions only names defined by earlier declarations,
  or by itself. No name is defined twice. (`envClosed`, `openedClosed`, `namesUnique`;
  for U, the kernel checks it, A6.)
- **K2 Faithful openings.** Every declaration of E and D is the committed declaration
  (`envOpened`, `openedOnRoot`); statement-only openings are of theorems, safe
  definitions and safe opaques.
- **K3 Built-ins.** Each kernel treats some names specially (nanoda: `Nat` and its
  operations, `Bool.true`/`false`, `String`, `Char`, `List`, `Quot` and its operations,
  `eagerReduce`): it computes on them without reading their declarations. Each such
  name, if defined, is defined by an environment declaration (`notReserved`, `fresh`).
  The list is part of the kernel's `config` hash.
- **K4 Safe module.** U contains no axioms, `Quot`, `unsafe` or `partial` declarations
  (`userKinds`).
- **K5 Axioms.** `ax(d)` of every declaration in E and D is what the environment or
  the dependency committed; for U the guest computes it (`axiomsOK`).

## Assumptions

| # | Assumption |
|---|---|
| A1 | RISC Zero succinct receipts are perfect: a receipt for `(I, J)` exists only if some run of `I` produced `J` (knowledge soundness), and it shows nothing except `J` (zero knowledge). |
| A2 | SHA-256 is an injective free function: no collisions, no inversion. That hashes of different domains differ is not assumed: it is proved for the formats (`Formats/Hash.lean`). |
| A3 | ML-DSA-87 is unforgeable: only the holder of `sk` can make a signature that verifies with `pk`. |
| A4 | Fewer than `k` of the verifier's list signers are compromised, and honest signers sign only correct lists: each `accepted` image is the reproducible build of the published guest with the kernels it lists; each `accepted` environment is a release of Lean (and its packages) exported faithfully: closed (its declarations mention only its names), every declaration with `ax(d) ⊆ Ax` holds, and every built-in name of a listed kernel means what that kernel assumes. |
| A5 | The guest is correct (lemma from Phase 2): if a run of `I` produces `J`, every check of "Run" holds for its input. |
| A6 | Kernels resolve names: given a context satisfying K1, a kernel accepts a module only if each of its declarations mentions only names defined before it, or by itself, and defines no name twice. |
| A7 | Some kernel of every accepted journal is sound: at least one clause of the verifier's policy contains only sound kernels. A sound kernel, given a context satisfying K1–K5, accepts declaration `d` with `ax(d) ⊆ Ax` only if `d` holds whenever the context declarations with `ax ⊆ Ax` hold, names read as the kernel reads them. |
| A8 | Meaning is local: whether a declaration holds depends only on the declarations of the names it reaches. |
| A9 | Statement-only openings are weaker: what a kernel proves from a declaration's statement holds of any value that satisfies the context, in particular of the declaration's own value. (In the model, A7 holds over every completion of the kernel's reading.) |

A1–A5 are the protocol's; A6 and A7 are the kernels'; A8 and A9 are Lean's, as A4's
"holds" is. There is no probability: the real bounds (about 98 bits for RISC Zero, the
security of SHA-256 and ML-DSA-87) are outside the model.

## Properties

**P1 Soundness.** If `V(L, receipt, leaves)` accepts `J`, there is a tree of runs of
image `J.self_id` over `J.env_root`, with `J` at the root, such that:

- every kernel in `J.kernels` accepted the declarations of every run, over the
  environment and the openings of its dependencies;
- the leaves are exactly the final interface;
- every name a leaf mentions is a leaf or an environment declaration, no leaf defines an
  environment name, and each leaf and every name it reaches means to a reader what it
  meant to the kernels;
- each leaf's axiom set is its `ax(d)`, a subset of `Ax`;
- under A6–A9, every leaf holds, its names read as the environment's declarations or as
  other leaves.

**P2 Approval.** If `V` accepts `J`, the holder of the key behind `J.owner` approved `J`.
For each `(X, m, Y)` in `J.uses`, the holder of the key behind `Y` approved a run whose
interface root is `X`, and the tree uses that run. Nobody can be added to `owner` or
`uses` without their approval, and no module of another owner in the tree is missing
from `uses`.

**P3 Zero knowledge.** For an honest prover, two developments that give the same `J` and
the same leaves give receipts that the attacker cannot tell apart. A final receipt and
its leaves show:

- the public leaves: theorem statements, and definitions in full (a definition's body
  can contain proof terms, and these are shown);
- each leaf's axiom set and origin;
- `iface_size`, `owner`, `uses` (with the module names of other owners), `kernels`,
  `note`, `env_root`, the image ID, `module`.

The receipt does not show the cycle or segment count: in RISC Zero 3.1 the claim of a
succinct receipt has no such field, its post-state is fixed, and the seal has a fixed
size. An owner who opens a module to another owner shows that owner its cone
(statements, and definitions in full) and the salted hashes of the rest.

**P4 Composition.** If the receipts of the dependencies satisfy P1 and P2, the receipt
of a run over them does too. P1 and P2 follow by induction on the tree.

## Authorship

The approval in check 9 shows that the owner approved `J`; there is no separate
authorship claim.

Approvals are checked only where the owner changes, because each check costs about
13.6 M cycles (spike, 2026-12-14: 11.1 M to decode the public key, 2.4 M to verify). One
check per build, plus one per module of another owner. P2 still holds:

- a module that names another owner reaches `uses` only through a run that checked that
  owner's approval of it;
- a final receipt names its owner only if the owner approved its `J`. That approval
  covers the owner's own modules, which `uses` does not list: anyone can make a module
  receipt with any `owner`, but it reaches an accepted journal of that owner only through
  a run the owner approved.

**Limits.**

- An approval never expires, and an owner key cannot be revoked yet (needs state).
- An approval of `J_d` works for anyone who holds `J_d`, its receipt and the openings
  they need: it is how a module is cited.
- An owner who reuses a module across builds with different keys makes it a module of
  another owner: it appears in `uses` and links the builds. A module run reused across
  builds links them too (same journal, same salted leaves).
- Definitions in a cone go, in full, to every owner a module is opened for; proofs go
  to nobody.

## Versioning

Rule: **every trusted component has an exact ID** (a content hash or a git commit, never
a name or a floating version), recorded in a machine-readable field where the verifier
decides whether to trust it.

| Component | Exact ID | Recorded in |
|---|---|---|
| Guest (Margin's checker code) | Margin release and git commit; the image ID | `L.checkers` entry |
| Kernels | kernel IDs (name, version, source commit, patch hash, configuration hash with built-in names) | journal `kernels`; `L.checkers` entry |
| Allowed axioms `Ax` | compiled into the image | `L.checkers` entry (`axioms`) |
| Guest dependencies and runtime | `SHA-256` of the guest's `Cargo.lock`; `risc0-zkvm` version | `L.checkers` entry |
| Guest toolchain | RISC Zero Rust toolchain version; digest of the build Docker image | `L.checkers` entry |
| Proof system | RISC Zero version; recursion control root | `L.checkers` entry; the verifier |
| Environment | `env_root`; Lean version and githash; exporter; Lake packages and `lake-manifest.json` hash; `checked_by`; the envbuild commit that computed `ax`; root format version | `L.envs` entry |
| Verifier | release, git commit, signed checksums | release signatures; printed by the verifier |
| Trust lists | the manifest's `sequence`, `not_after`, file hashes; signer keys | the manifest and its signatures |
| Formal proofs (Phase 2) | commit of the specification and of the proofs | `L.checkers` entry |

A revoked image forces every module checked with it to be proved again: dependencies
must share the image (`depsSameImage`).

## What a receipt guarantees today

The design allows several kernels; the default policy today has one. With it, an
accepted receipt means:

- **nanoda** (not formally verified) accepted the user's declarations. con-ron is in the
  image, but its cost is too high for the default (`docs/kernels.md`);
- **Lean's C++ kernel** checked the environment when it was exported (`checked_by`); no
  kernel in the guest re-checks it, and envbuild's conversion to `env_root` (with the
  axiom sets) is trusted, recorded by its commit;
- **Margin's own code** (not yet formally verified) enforced the kernel contract, applied
  the axiom policy and built the interface.

The goal stays two independent kernels (roadmap Phase 1).

## Model

A strand space in Lean, on top of
[StrandsLean](https://github.com/matteobusi/strandslean), on branch `model/strands` in
`model/`. Read `model/MarginModel/Protocol.lean` (every definition), then
`model/MarginModel/Properties.lean` (every property, checked against its proof);
`model/README.md` explains the rest.

**Correspondence.** Every check of "Run" is a constructor of `Check` and every check of
"Verification" one of `VCheck`, with the same name, except:

| Check | In the model |
|---|---|
| `userKinds`, `kernelsInImage` | none: the model has only definitions and theorems, and a kernel is a parameter of the image |
| `kernelsAccept`'s kernel contract | `WellScoped` (K1), `BuiltinsStd` (K3), `axiomsOK` (K5), hypotheses of A6 and A7 |
| statement-only environment openings | `Input.stmtOnly`; A9 is `Completes` in A7; each run is read in full (`fullMeaning`) |
| `receiptOK` | A1: a receipt is a symbolic term made only by a run |
| `envListed`'s `env_require` | A4: listed environments are correct |
| `allLeaves` | `allLeaves`, `distinct`, `onRoot` |

In the protocol model, hashes are numbers, injective with disjoint ranges (A2), so it
checks the protocol's logic. The formats are in `Formats/`: every encoding reads back one
way, and each hash property the model assumes (the fields of `HashFn`) holds for them
unless SHA-256 has a collision. The two are linked by those field names, not by an
instance: the model's declarations are a structure over any syntax, the formats' are
CE's. Not in
`Formats/`: the guest's private input (parsed, never hashed or signed whole) and the
trust lists' JSON (signed as bytes).

**Results.** `receipts_valid` (P1, P2, P4: every receipt in an execution was made by a
run whose approvals are genuine and whose dependencies are valid); `verifier_sound` (P1
and P2 for an accepted receipt); `published_true` (P1's last item, for any semantics of
statements satisfying A8); `public_entries_proof_free`; `proofs_not_transmitted`;
`openings_show_one_leaf` (both weaker than P3, which is not proved). No `sorry`, only Lean's standard axioms.

**Each check is needed.** For each check the properties use, `Sanity/` has an execution
without it in which a published leaf states `False` or is false, an owner never
approved, or a leaf does not mean what the kernels checked. The toy kernels behave like
nanoda where it matters: they trust their context, and compute on a built-in name. Not
needed: `depsPrivate` (a public interface's leaves have another format and cannot be
opened), `exportsIn` (about what the owner wanted published, not soundness), `coneEnv`
(implied by A6), `kernelsNonempty` (implied by a sound policy; it fails early),
`kernelsListed` (implied by `imageListed` and A4), `recent` (the model has no time: A4 is
stated for the lists the verifier accepts).

**Findings so far.** The model found three protocol bugs, all fixed above: the guest
did not close environment and dependency openings (a private `Real.pi` changed what the
environment's `Real.sin` meant to the kernels); names could be captured across
dependencies (`A`'s `L : d = 0` read with `B`'s `x`); and closure without a way to tell
environment names from a dependency's own was not enough (`A`'s own `Real.pi`). An
independent review found the rest of the changes in this version: built-in names (K3),
names defined by inductive blocks, diamonds, per-leaf salts, the axiom rule, and A6/A7
stated for what kernels actually guarantee. Each of these is now in the model, with an
attack for each new check (`envClosed`, `fresh`, `notReserved`, `namesUnique`,
`axiomsOK` with `sorryAx` in the environment); inductive blocks are modelled as their
names (below). Statement-only environment openings and A9 are modelled too; they needed A4 to
say that environments are closed (a statement-only opening hides the names its body
mentions, which a reader still reads as the environment's). Per-leaf salts are modelled
with who learns which salt (`openings_show_one_leaf`); stating that property showed that
a run's salt must be fresh: the spec kept one salt per module, so leaf `i` of a rebuilt
module had the salt of leaf `i` of the old build.

**Inductive blocks** are modelled as their names, in order, each a separate declaration
(types, then constructors, then the recursor: each mentions only earlier names). Every
check is stated per name (over `names(d)`), so this loses nothing the properties use. The
model allows more than the protocol (a block's names opened separately, or from
different dependencies), so what it proves holds a fortiori. A property that needed a
block's names to stay together would need blocks in the model. A check written over
`key(d)` instead of `names(d)` is an implementation bug, for the refinement proof to
catch.

**What is a parameter.** The syntax of statements and bodies (`Syntax`: the protocol
reads it only for the names it mentions), what statements mean (`Semantics`, under A8),
and the kernels (`Accepts`, under A6 and A7): the properties hold for every instance,
Lean's included. `Sanity/` uses toy instances only to show the properties are not
vacuous and to build the attacks.

**Not modelled:**

- that Lean's semantics meets A8 and its kernels A6 and A7 (assumptions); names as
  hierarchies (only their equality matters); declaration kinds other than definitions
  and theorems (inductive blocks are their names; user axioms are refused);
- CE's bytes; that a salted hash hides what it hashes (the model has who gets which
  salt, `openings_show_one_leaf`, not hiding);
- time, revocation and list rollback; leaf origins; `note`; `env_require`; P3 as
  indistinguishability.

A5 is Phase 2: `Check` becomes the specification that the Aeneas output of `margin-core`
must refine.

## Decisions

| Decision | Why |
|---|---|
| One journal kind; a final receipt is a module with a public interface | one rule set; ready for public reuse later |
| `owner` never zero; anonymous = a fresh key per build | no special case; a key per module would show the module count |
| `uses` lists "X by Y" for modules of other owners only | citation, not co-authorship; the owner's own module count stays private |
| One axiom rule: `ax(d) ⊆ Ax` for every user declaration; user declarations are never axioms | the forbidden constants are axioms outside `Ax`; one rule for libraries and results |
| Every name a user declaration defines is proved absent from the environment, in every run | no shadowing of environment names; environment names in dependency leaves need no tags; built-in names stay the environment's |
| Environment root version 4 with a name tree | absence proofs must cover constructors and recursors |
| Built-in names of each kernel in its kernel ID, refused in user declarations | kernels compute on them without reading their declarations |
| The guest closes environment and dependency openings (K1) | kernels trust the context they are given |
| Closure for each dependency a declaration is opened from | names are unique only within a run; diamonds must agree |
| Cones follow statements and definition values, never proofs; theorems opened statement-only | modular checking (each run checks its own proofs), proofs stay private; con-ron needs a mode for statement-only context (`docs/kernels.md`) |
| A cite approval names no citer | the openings decide who can cite; one signature per module |
| Formats defined in Lean (`Formats/`), the prose describes them | encodings proved to read back one way; A2 reduced to SHA-256 collisions; the target `margin-core` refines |
| CE's bytes left to `margin-core`; the protocol fixes only its requirements | they depend on the exporter and the kernel interface; the refinement target should match the implementation's types |
| Every hash and signed message starts with its domain as a `str` (no bare tag bytes, so no RFC 9162 `0x00`/`0x01`) | one rule for domain separation, proved once; RFC 9162 keeps only the tree shape |
| Public leaves sorted by name hash; the verifier recomputes the root from all of them | positions and distinct names checked at once |
| A salt per private leaf | unopened leaves on audit paths confirm no guesses |
| Owner approval checked in the guest, where the owner changes | nobody named without consent; one signature per build instead of one per run |
| Dependencies: same image and same `env_root` | simple; revisit for environment receipts |
| Two approval domains, `publish` and `cite` | the purpose is what the owner signs, not only a field of the journal; an approval for one purpose is never valid for the other |
| Kernel IDs with version, source commit, patch hash and configuration hash | trust and distrust exact kernel versions over time |
| `kernels` in the journal, as an intersection over the tree; the verifier's policy decides | distrusting a kernel needs no revocation |
| Trust lists signed as one manifest | an old environment list cannot be combined with a new checker list |
| Verifiers mark non-environment names in statements | published definitions and instances change what a statement means |
| Symbolic model on StrandsLean, receipts as `zk i j` without the witness as subterm | one framework now and for the stateful parts later |

## Possible extensions

Not designed; to add only if real developments need them.

- **Theorems exported with their proof**, for proofs that unfold a theorem of another
  module of the same owner. The owner marks the export; its leaf carries a flag, and the
  guest opens it in full only in runs with the same `owner` (other owners get its
  statement). What the proof mentions joins the cone under the usual rules.
- **Cite approvals that name the citer**: `cite(J_d, owner')`. Passing openings on would
  then leak their content but not the right to cite. One signature per citer instead of
  one per module.

## Open questions

- **Environment receipts.** con-ron needs every environment declaration in full and
  re-checks it in every run, which is out of reach for large environments
  (`docs/kernels.md`). Checking an environment once, in a receipt that runs can reuse,
  needs its own design. It would also replace trust in envbuild's conversion.
- **Public reuse** of final receipts as dependencies.
- **State**: approval expiry, owner-key revocation, the verifier's memory of list
  sequences.
