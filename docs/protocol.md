# Protocol (draft for DESIGN.md v2)

Status: draft, 2026-12-16. Not implemented.

This document is the specification that `margin-core` will implement, derived from the
symbolic model (`model/` on branch `model/strands`), which checks it. The current
implementation is legacy: nothing here keeps compatibility with it. Every check of the
guest and of the verifier has a name; the model has one constructor with the same name
("Model", below).

## Scope

In scope: the parties, the formats (to the byte, except CE's, of which only the
requirements are fixed: "Formats"), what the guest and the verifier check, what the guest
guarantees to the kernels, the assumptions and the properties.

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
specification (the `refs` of `Formats/Draft/CE.lean` included), with one rule beyond it:
the bound on `uvar`. `margin-core`'s encoders and parsers must refine it.

- `H` is SHA-256; `‖` is concatenation.
- `u8` is a byte; `u32` is 4 bytes, little-endian; `uvar` is unsigned LEB128, shortest
  form, at most `2^64 − 1` (the Lean's `uvar` is unbounded); `str` is the UTF-8 byte length (`uvar`), then the bytes,
  which must be valid UTF-8; `list` is the count (`uvar`), then the elements; a 32-byte
  digest is its bytes. Byte strings are ordered lexicographically, a proper prefix first.
- `CE` is the canonical encoding of Lean's names and declarations. Its bytes are fixed
  with `margin-core`, in the Aeneas phase, shaped to the implementation's types. The
  protocol fixes only what it must satisfy (`DeclForm` in `Formats/Hash.lean`, with its
  laws):
  - encodings of names and declarations that read back one way;
  - everything a kernel checks, in the form a kernel receives it (no recursors: kernels
    generate them);
  - a statement form for `header(d)`, **determined by the key, universe parameters, type
    and kind** (theorem, definition or opaque) of `d`, so that it holds no value and no
    proof; it is not the encoding of any full declaration and is its own header;
  - `key(d)`, `names(d)`, `refs(d)`, `header(d)` and `entry(d)` as functions of `d`, as
    defined below; `header` and `entry` keep the key, the names and the kind; `names(d)`,
    when not empty, starts with `key(d)`. The guest computes `names(d)` only for what it
    may get as a user declaration or a dependency's entry (never a nested block); for an
    environment opening it uses the list the declaration leaf commits (A4);
  - `refs(d)` exactly as `Decl.refs` of `Formats/Draft/CE.lean`, which declarations
    are assumed (axioms and statement forms) exactly as `Decl.assumed`, and `names(d)`
    of a non-nested declaration exactly as `Decl.names`. These are
    normative: they are about Lean's syntax trees, not bytes, and the laws alone would
    allow a `refs` that is always empty, which makes every closure check vacuous, or an
    axiom that is not counted in `ax`.

  `Formats/Draft/CE.lean` is a CE that meets these; its bytes are not normative.
- **Versions.** Every domain starts with the format version, `ce1`. CE's bytes, once
  fixed, are part of `ce1`: any change to them or to any format here is a new version
  with new domains (`ce2/…`), so that no hash, root or signed message of one version is
  valid in another. `Ax` is part of the version too, and so are owner IDs and approvals:
  a new version gives every owner a new ID, on purpose. So are the rules: the checks of
  "Run" and "Verification", the kernel contract and what A4 asks of an image. A change
  to them that changes what an accepted receipt means is a new version, with new domains,
  even if no encoding changes. The one exception is the trust lists' domain, `margin/lists/v2`: lists
  hold entries of several versions. **Protocol v1** is `ce1` with the lists of
  `margin/lists/v2`. `ce1` is this document's: it is frozen when v1 is released, and
  until then may change without a new name. The legacy code and releases up to 0.0.9
  hash `ce1/…` domains without the length prefix and are not `ce1` in this sense: no
  list may carry their roots or images as `format_version: "ce1"`, and no list signed
  before the v1 release carries any `ce1` entry.
- **Every hash has a domain**: every hash that the guest or the verifier computes or
  checks over protocol data is `H_dom(x) = H(str(dom) ‖ x)`, and every signed message
  starts with its domain the same way. Domains are distinct strings, so hashes of
  different kinds differ unless their two inputs collide. (Hashes of files that only identify
  them, such as the trust lists' file hashes and `guest_lock`, are plain SHA-256.)

Every encoding reads back one way: an encoding followed by any bytes determines the value
and the rest (`Codec.unamb`), which is what a parser of untrusted bytes needs, and what
makes hashing injective. A parser accepts exactly the encodings of canonical values
(`Parses`, with each format's `Canonical`) and refuses anything else, never normalizing
it: a journal is `CE(J)` with no trailing bytes, `public` is `0` or `1`, `uvar` is in
shortest form, and sorted lists are strictly sorted (so with no duplicates). For these formats every hash
assumption of the model (A2) holds unless two of the inputs hashed collide, inputs each
theorem names (`CollisionIn`, `Formats/Hash.lean`), and audit paths and absence proofs
are sound in the same sense (`Formats/Paths.lean`).
`Formats/Vectors.lean` has conformance vectors, checked by Lean's kernel: exact bytes for small values, the bytes hashed for every domain but the trust lists' (for given input digests: SHA-256 itself is the library's), RFC 9162 tree shapes, a journal and its approval messages. An implementation must reproduce them.

### Declarations and names

- `names(d)`: the names that declaration `d` adds to an environment, exactly those Lean's
  kernel adds, in its order: its name; for `Quot`, `Quot`, `Quot.mk`, `Quot.lift` and
  `Quot.ind`; for an inductive block, its types, then the constructors of each type, then
  the recursor `T.rec` of each type. (Nested blocks, whose auxiliary recursors depend on
  the kernel's analysis, are refused in modules in `ce1`: `userKinds`. For a nested
  environment block, `names(d)` includes the auxiliary recursors `T.rec_1`, …, as Lean's
  kernel added them at export; the guest does not compute them but takes `names(d)`
  from the opening, which the declaration-tree leaf commits.) `key(d)` is the
  first of them. Every rule about names below is about
  every name in `names(d)`; `key(d)` only orders and identifies leaves. A declaration
  *defines* `n` if `n ∈ names(d)`. A block is one declaration: it is opened, published
  and resolved whole.
- `refs(d)`: the names that `d` mentions, in its type, value and proof: every constant;
  the structure of every projection (`proj`); `Nat` for a natural-number literal and
  `String` for a string literal (the names kernels expand literals into are environment
  names, A4). For a block, those of its types and constructor types. Not the names `d`
  defines, and not `all` (a definition's mutual siblings, which it defines or which come
  later).
- **Safe**: a definition whose safety is `safe` (not `unsafe` or `partial`), or any
  other declaration not marked `unsafe`. Lean's kernel never lets a safe declaration
  mention an unsafe or partial one.
- `header(d)`: the statement form of `d` (name, universe parameters, type, kind) if `d`
  is a theorem, a safe definition or a safe opaque constant; otherwise `d` itself. A
  kernel takes a statement form as an axiom.
- `entry(d)`: `header(d)` if `d` is a theorem, otherwise `d`. Leaves commit entries, and
  dependency openings are entries: a theorem's statement, anything else in full.
- `ax(d)`: the axioms that `d` depends on, transitively, through types, values and
  proofs, and `d` itself if it is an axiom or a statement form (both are taken without
  checking). Strictly sorted by `CE(n)` as bytes.
- `name_hash(n) = H_{ce1/name}(CE(n))`, `decl_hash(d) = H_{ce1/decl}(CE(d))`,
  `axioms_hash(A) = H_{ce1/axioms}(CE(A))`, `names_hash(d) = H_{ce1/names}(CE(names(d)))`.

### Environment root

Two Merkle trees, shaped as in RFC 9162 (§2.1.1: `n ≥ 2` leaves split at the largest
power of two below `n`), with interior nodes `H_{ce1/node}(l ‖ r)`, the root of no leaves
`H_{ce1/empty}()`, and the root of one leaf its hash. Digests are compared as 256-bit
big-endian numbers (byte by byte).

- the **declaration tree**, one leaf per declaration, sorted by `name_hash(key(d))`,
  strictly increasing (keys are unique):
  `H_{ce1/leaf/env-decl}(name_hash(key(d)) ‖ decl_hash(header(d)) ‖ decl_hash(d) ‖ axioms_hash(ax(d)) ‖ names_hash(d))`;
- the **name tree**, one leaf per name `n` in `names(d)` of every declaration, sorted by
  `name_hash(n)`, strictly increasing: `H_{ce1/leaf/env-name}(name_hash(n) ‖ name_hash(key(d)))`.

`env_root = H_{ce1/env-root}(decl_root ‖ uvar decl_count ‖ name_root ‖ uvar name_count)`:
the sizes are committed, so audit paths are checked against them. The name tree lets the
guest prove that a name is **not** defined by the environment, constructors and
recursors included.

An **audit path** is `(index: uvar, size: uvar, siblings: list of 32 bytes)`, verified as
in RFC 9162 §2.1.3.2 with Margin's node hash (`climbFrom` in `Formats/Hash.lean`), with
`size` equal to the committed size and `index < size`.

**Absence proof** of name `n` against `env_root` (`Absent` in `Formats/Hash.lean`): the
run gives `decl_root`, `decl_count`, `name_root` and `name_count` once, checked against
`env_root`; then, for `n`, two name-tree leaves `(name hash, key hash, path)` at indices
`i` and `i + 1` with `h_i < name_hash(n) < h_{i+1}`; or the first leaf alone (index `0`)
if `name_hash(n) < h_0`; or the last alone (index `name_count − 1`) if it is greater; or
nothing if `name_count = 0` and `name_root = H_{ce1/empty}()`.

### Openings

- An **environment opening** (`EnvOpening`) is a declaration `d` of the declaration tree,
  with `ax(d)`, `names(d)` and its audit path: `full(d)`, or `stmt(h, decl_hash(d))`,
  the bytes `h` of `header(d)`, for a theorem, safe definition or safe opaque. The guest
  checks the leaf from `h`'s hash and the given `decl_hash(d)`, gives the kernels `d`, or
  `h`: never a declaration it did not hash, and uses the names it was given, which the
  leaf commits (`envOpening_sound`: they get `d` or `header(d)`, with `ax(d)` and
  `names(d)`).
- A **dependency opening** (`DepOpening`) is a leaf of a dependency's interface:
  `entry(d)` (a theorem's statement, anything else in full), `ax(d)`, the leaf's salt and
  its audit path, for each dependency it is opened from (see "Diamonds"). Leaves commit
  entries, so the kind cannot change and a definition cannot be opened without its body;
  proofs never leave their owner, and no leaf commits to one.

Openings travel between owners, so their bytes are fixed (`Formats/Hash.lean`).

### Interface leaves

Both interfaces have one leaf per declaration of the interface, sorted by
`name_hash(key(d))`, strictly increasing (so no declaration twice, and an index shows
nothing of the run's order); there are fewer than `2^32`. With `e = entry(d)`, a **private** interface (module run)
has:

```
s_i     = H_{ce1/leaf-salt}(salt ‖ u32 i)
leaf_i  = H_{ce1/leaf/private}(s_i ‖ name_hash(key(d)) ‖ decl_hash(e) ‖ axioms_hash(ax(d)))
```

`salt` is 32 random bytes chosen by the owner, **fresh for each module run**, and kept
with that run's journal (to open its leaves later). An opening shows `s_i`, never
`salt`. Each leaf is salted, so the hashes of unopened leaves on an audit path confirm
no guess about them. A salt reused across runs gives leaf `i` of a later run the salt of
leaf `i` of an earlier one: whoever had that opening could confirm guesses about the new
leaf.

A **public** interface (final run) has:

```
leaf = H_{ce1/leaf/public}(name_hash(key(d)) ‖ decl_hash(e) ‖ axioms_hash(ax(d)))
```

A leaf depends on a theorem's statement, never on its proof. A public leaf is not
salted: the leaves are published. A leaf does not say which owner declared it: `uses`
lists the modules of other owners, not who declared which leaf.

### Journal

`CE(J)` (what the receipt commits) is the magic `"MJ1"`, then the fields in this order
(`Formats/Journal.lean`). Sorted lists are sorted by their elements' encodings, as
bytes:

| Field | Encoding | Meaning |
|---|---|---|
| `self_id` | 32 bytes | image this run required of its dependencies; the verifier requires it to be the receipt's image |
| `kernels` | `list` of kernel IDs, strictly sorted by encoding | the kernels that accepted every run of the tree |
| `env_root` | 32 bytes | the environment |
| `owner` | 32 bytes | hash of the owner's public key (anonymous: a fresh key) |
| `uses` | `list` of `(32 bytes, str, 32 bytes)`, strictly sorted by encoding | `(iface_root, module, owner)` of each module in the tree whose owner is not `owner` |
| `module` | `str` | Lean module name (informational) |
| `public` | `u8` (0 or 1) | final run (published interface) or module run |
| `note` | `str` | text from the owner, public, covered by the approval; empty if none |
| `iface_root` | 32 bytes | root of the interface |
| `iface_size` | `uvar` | number of leaves |

`uses` is the union, over the dependencies `d`, of `d.uses` and (if
`d.owner ≠ owner`) `(d.iface_root, d.module, d.owner)`, minus the entries whose owner is
`owner`. Modules of the same owner are not listed: their count stays private.

A **kernel ID** is `(name: str, version: str, source: 20 bytes, patches: 32 bytes,
config: 32 bytes)`, encoded in that order: the upstream name, release and git commit;
`patches = H_{ce1/kernel-patches}(list of (str file name, list u8 contents))` of Margin's
patches, strictly sorted by the file name's UTF-8 bytes (zeros if none); and
`config = H_{ce1/kernel-config}(list u8 configuration ‖ list str built-in names)`, the
kernel's configuration as compiled into the image (for nanoda: its JSON configuration)
and its built-in names (K3), in Lean's text form, strictly sorted by UTF-8 bytes
(`Formats/Journal.lean`); the
text form only identifies the kernel: the guest compares names as CE names. Its text form
is `name@version/source/patches/config`, each hash in lowercase hex; `name` and
`version` contain no `@` or `/`. `source` is a git commit (SHA-1; an upstream that moves to SHA-256
commits needs a new version): the image, a reproducible build vouched for by A4, is what
fixes the code. The adapter that connects
the guest to a kernel is part of the image, not of the kernel ID: its correctness is
A5's.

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
which one it is signing. Trust lists use `margin/lists/v2`; list keys are never owner
keys. Owner keys for `ce1` are fresh: a key that signed anything in the legacy protocol
(authorship claims) is not used, so no legacy signature can be read as an approval.

## Run

One run of guest `I` checks one module.

**Private input:**

- `env_root`, with `decl_root`, `name_root` and their counts; environment openings;
  absence proofs;
- the receipts of the dependencies (`deps`) and the dependency openings;
- the user declarations of the module, in dependency order;
- `kernels`: the kernels to run, by kernel ID;
- `exports` (the guest computes the interface from them); `public`; `owner`; `note`; in
  a module run, `salt`;
- approvals: in a final run, the owner's approval of this run's `J`; for each dependency
  whose owner is not `owner`, that owner's approval of `J_dep`.

Its bytes are `Input` in `Formats/Input.lean`. Only the prover makes it and only the
guest reads it: every check is on parsed values, so its format is no trust boundary.

**Checks.** The guest commits `J` only if every check holds. Each name is a constructor
of `Check` in the model.

1. Environment.
   - `envOpened`: every environment opening is on `env_root` (its path in the declaration
     tree), and is safe, so a run never needs an unsafe or partial one. A statement-only one is of a theorem, a safe
     definition or a safe opaque, and the kernels get its header bytes (as an axiom of
     that name, universe parameters and type).
   - `envClosed`: the environment openings are in dependency order: each mentions only
     names defined by earlier openings, or by itself.
2. Dependencies.
   - `depReceipts`: the receipt of each dependency verifies
     (`env::verify(self_id, J_dep)`).
   - `depsSameImage`: `J_dep.self_id = self_id`.
   - `depsSameEnv`: `J_dep.env_root = env_root`.
   - `depsPrivate`: `J_dep.public = false` (until public reuse is designed).
   - `openedOnRoot`: each dependency opening is a leaf of each dependency it is opened
     from, all with the same entry and `ax(d)`.
   - `openedClosed`: the dependency openings are in dependency order, and, for each
     opening `o` and each dependency `D` it is opened from, every name in `refs(o)` (of
     what is opened: a theorem's entry mentions only its statement) is defined by an
     environment opening, by `o` itself, or by an earlier opening also opened from `D`.
   - `depsUsed`: something is opened from each dependency (a dependency in `uses` is one
     the run built on, and citing a module needs its owner's openings).
3. Names.
   - `fresh`: every name in `names(d)` of every user declaration has an absence proof
     against `env_root`.
   - `notReserved`: no name in `names(d)` of a user declaration is a built-in name of any
     kernel in the image (K3), compared as CE names. The image's built-in names are fixed
     with it, so every run of a tree refuses the same ones.
   - `namesUnique`: the names in `names(d)` of all environment openings, dependency
     openings and user declarations, taken together, have no repetition.
4. Declarations.
   - `userKinds`: every user declaration is a definition, a theorem, an opaque constant
     or an inductive block with at least one type, in full, and safe: no axioms, statement forms, `Quot`,
     `unsafe` or `partial` declarations, and no nested inductive blocks (whose names
     depend on the kernel's analysis). Nanoda runs with every axiom permitted, and a
     kernel takes a statement form as an axiom: both are refused here, and also by
     `axiomsOK` and `fresh` (such a declaration's own name is in its `ax`, and the names
     in `Ax` are environment names).
5. Kernels.
   - `kernelsInImage`: every kernel in `kernels` is compiled into the image.
   - `kernelsAccept`: each kernel in `kernels` accepts every user declaration, in order,
     after the environment openings and the dependency openings.
6. Axioms.
   - `axiomsOK`: for every user declaration `d`, the guest computes `ax(d)` from the
     `ax` of the declarations it mentions: the committed `ax` of an environment or
     dependency declaration (a dependency's theorem, opened as a statement form, adds its
     committed `ax`, not its own name), the computed `ax` of an earlier user declaration,
     and `d` itself if it is an axiom or a statement form (which `userKinds` refuses). A
     name `d` mentions that resolves to no declaration of the context or the module
     refuses the run. It records it,
     and requires `ax(d) ⊆ Ax`, the version's allowed axioms (`propext`, `Quot.sound`,
     `Classical.choice`). `sorryAx`,
     `Lean.ofReduceBool`, `Lean.ofReduceNat` and `Lean.trustCompiler` are axioms outside
     `Ax`: no other forbidden list is needed.
7. Interface. The guest computes the interface: the cone of `exports` ("Interface",
   below) over the run's declarations, its leaves sorted by name hash, strictly
   increasing. It is refused unless every export is defined by a user declaration. The
   model states the result by its properties:
   - `exportsIn`: every export is defined by a user declaration, and is in the interface;
   - `ifaceCone`: every interface declaration is in the cone of the exports;
   - `coneClosed`: for every name in `refs(entry(d))` of an interface declaration `d`
     that a declaration of the run defines, that declaration is in the interface;
   - `coneEnv`: every other name in `refs(entry(d))` is an environment name.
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
the declarations whose names `refs(entry(d))` mentions, through the dependencies; it
stops only at the environment. `refs(entry(d))` is the type, and, for anything but a
theorem, the value (of a definition or opaque) or the constructor types (of a block).

| | Private (module run) | Public (final run) |
|---|---|---|
| follows | `refs(entry(d))` | `refs(entry(d))` |
| leaves | salted entries | unsalted entries |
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
build on `d`, and **publish any entry it was given**: statements, and definitions in
full, never proofs. That the interface is the cone of the citer's own exports restricts
nothing, since the citer writes those (`def w := L` puts `L` in the cone); a leaf does
not say which owner declared it, and `uses` names the cited owners. An owner gives
openings only to those it would let publish them. The approval does not name who may cite: a run must open
something from each dependency (`depsUsed`), so citing needs openings, which only the
owner has; whoever receives them can pass them on, with the right to cite (see
"Possible extensions"). Without `depsUsed`, anyone holding `J_d`'s receipt and the
approval could list `d` in `uses`.

## Verification

`V(L, receipt, leaves)` accepts `J` if and only if every check holds. Each name is a
constructor of `VCheck` in the model. The receipt is RISC Zero's `Receipt`, serialized
as the release in the image's entry (`risc0.version`) serializes it; `leaves` is
`CE(list PubLeaf)` (`Formats/Hash.lean`); to mark names (below), the verifier also gets
`EnvNames`, the environment's tree roots and sizes and its name tree, checked against
`env_root` (`Formats/Input.lean`). An owner gives a citer a `Citation`: the module's
journal, receipt, `cite` approval and openings.

1. `configOK`: the verifier's configuration has at least one list signer, a threshold
   `k > 0`, a kernel policy and an `env_require` policy, each with at least one clause,
   none empty.
2. `listsOK`: the lists name each image and each environment root at most once.
3. `signed`: the trust lists' manifest is signed by at least `k` of the verifier's `n`
   list signers, counted once per distinct key.
4. `recent`: the manifest's `sequence` is at least the verifier's floor, and the current
   time is strictly before its `not_after`.
5. `receiptOK`: the receipt is succinct and verifies against image `I`, with the control
   root of `I`'s entry; its claim has exit code `Halted(0)` and no unresolved
   assumptions. (The guest's `env::verify` of a dependency asserts the same, and the
   final receipt resolves every assumption.)
6. `imageListed`: `I` is in `L.checkers` with status `accepted` or `superseded`.
7. `isPublic`: `J.public = true`: a module receipt is never accepted on its own.
8. `selfId`: `J.self_id = I`.
9. `kernelsListed`: every kernel in `J.kernels` is listed for `I`.
10. `policy`: `J.kernels` satisfies the kernel policy: for every clause, one of its kernels
   is in `J.kernels`.
11. `envListed`: `J.env_root` is in `L.envs` with status `accepted` or `superseded`, and
   its `checked_by` satisfies the `env_require` policy.
12. `formats`: the entries of `I` and of `J.env_root` are of one format version the
    verifier implements (`V.format` in the model: one verification, one version), and `I`'s `axioms` are that version's `Ax`. A4 vouches for an entry only
    for its own version: an environment correct for `ce2` is read by a `ce1` image with
    `ce1`'s CE and `Ax`.
13. `allLeaves`: `leaves` are `J.iface_size` public leaves, sorted by name hash, strictly
    increasing, whose RFC 9162 root is `J.iface_root` (a root over a fixed count
    determines its leaves: `Formats.root_inj`).

The kernel policy is the verifier's choice: an allow-list of exact kernel IDs, in
clauses that must all hold (`docs/trust-lists-v2.md`). The default policy is part of the
signed lists.

A verifier reads a name as the declaration that defines it: the environment's, or the
published leaf whose `names(d)` contains it. A name is an environment name if the
environment's name tree has it, never by how it looks: a published definition or
instance changes what a statement means, even under a look-alike name. The verifier
must, for each published leaf:

1. show its axiom set;
2. list, apart from the statement, every non-environment name its statement reaches,
   through published definitions, values included;
3. show every subterm that mentions such a name, explicitly: notation, coercions,
   implicit and instance arguments are not hidden (`instance : OfNat Nat 2 := ⟨3⟩` makes
   `2 = 3` read as true);
4. show `note`, `module` and names as text from the owner, not as claims of Margin, with
   control and bidirectional characters escaped (a U+202E in a `«»` name reorders what
   follows it).

## Kernel contract

What the guest guarantees about what it gives each kernel: the environment openings
(E), the dependency openings (D), and the user declarations (U), in that order.

- **K1 Scope.** Every declaration mentions only names defined by earlier declarations,
  or by itself. No name is defined twice. (`envClosed`, `openedClosed`, `namesUnique`;
  for U, the kernel checks it, A6.)
- **K2 Faithful openings.** Every declaration of E is the committed declaration, or its
  statement form (`envOpened`; the bytes the guest hashed, `envOpening_sound`); every
  declaration of D is the committed entry (`openedOnRoot`). A statement form (of an
  environment theorem, safe definition or safe opaque, or of a dependency's theorem) is
  given to a kernel as an axiom with its name, universe parameters and type, so it is
  never a user declaration (K4). con-ron has
  no such mode yet (`docs/kernels.md`): with con-ron, a run opens the environment in full
  and has no dependencies.
- **K3 Built-ins.** Each kernel treats some names specially (nanoda: `Nat` and its
  operations, `Bool.true`/`false`, `String`, `Char`, `List`, `Quot` and its operations,
  `eagerReduce`): it computes on them without reading their declarations. Each such
  name, if defined, is defined by an environment declaration (`notReserved`, over the
  built-in names of every kernel of the image, and `fresh`). The list is part of the
  kernel's `config` hash.
- **K4 Safe declarations.** E contains only safe declarations (`envOpened`); U contains
  no axioms, statement forms, `Quot`, `unsafe` or `partial` declarations, and no nested
  blocks (`userKinds`; axioms and statement forms also by `axiomsOK` and `fresh`).
- **K5 Axioms.** `ax(d)` of every declaration in E and D is what the environment or
  the dependency committed; for U the guest computes it (`axiomsOK`).

## Assumptions

| # | Assumption |
|---|---|
| A1 | RISC Zero succinct receipts are perfect: a receipt for `(I, J)` exists only if some run of `I` produced `J` (knowledge soundness), and it shows nothing except `J` (zero knowledge). |
| A2 | Nobody finds a SHA-256 collision among the inputs the protocol hashes, or inverts it. (The model idealizes this as injective hashes with disjoint ranges, which no real hash is; the formats prove each such law unless two named inputs collide, `Formats/Hash.lean`. That hashes of different domains differ is proved, not assumed.) |
| A3 | ML-DSA-87 is unforgeable: only the holder of `sk` can make a signature that verifies with `pk`. |
| A4 | Fewer than `k` of the verifier's list signers are compromised, and honest signers sign only correct lists: each image not `revoked` is the reproducible build of the published guest of its format version with the kernels it lists; each environment not `revoked` is a release of Lean (and its packages) exported faithfully: its declaration keys are unique, each declaration leaf commits the `names(d)` Lean added, its name tree is strictly sorted and lists exactly those names, with the committed counts; it is closed (its declarations mention only its names); it defines the names in `Ax` and the names kernels expand literals into; every safe declaration with `ax(d) ⊆ Ax` holds (others are never opened, and nothing safe mentions them); every built-in name of a listed kernel means what that kernel assumes; and, for every nested block of a listed environment of its version, each kernel of a listed image adds exactly the names Lean adds (tested at listing). The default policy satisfies A7's clause condition. |
| A5 | The guest is correct (lemma from Phase 2): if a run of `I` produces `J`, every check of "Run" holds for its input, and each kernel adapter gives its kernel exactly the context and the module. |
| A6 | Kernels resolve names: given a context satisfying K1, a kernel accepts a module only if each of its declarations mentions only names defined before it, or by itself, and defines no name twice; and the names a kernel adds for `d` are exactly `names(d)`. |
| A7 | Some kernel of every accepted journal is sound: at least one clause of the verifier's policy contains only sound kernels. A sound kernel refuses a theorem whose type is not a proposition, and, given a context satisfying K1–K5 (in particular, a module without axioms or statement forms), accepts declaration `d` with `ax(d) ⊆ Ax` only if `d` holds whenever the context declarations with `ax ⊆ Ax` hold, names read as the kernel reads them. |
| A8 | Meaning is local: whether a declaration holds depends only on the declarations of the names it reaches. |
| A9 | Statement-only openings are weaker: what a kernel proves from a declaration's statement holds of any value that satisfies the context, with built-in names standard, in particular of the declaration's own value. (In the model, A7 holds over every completion of the kernel's reading.) |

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
- each leaf's axiom set is a subset of `Ax`;
- under A6–A9, every leaf holds, its names read as the environment's declarations or as
  other leaves.

**P2 Approval.** If `V` accepts `J`, the holder of the key behind `J.owner` approved `J`.
For each `(X, m, Y)` in `J.uses`, the holder of the key behind `Y` approved a run whose
interface root is `X`. Nobody can be added to `owner` or
`uses` without their approval. Every other owner whose module is in the tree appears in
`uses` (not every module: a module of `Y` that only `Y`'s own modules build on is not
listed).

**P3 Zero knowledge.** For an honest prover, two developments that give the same `J` and
the same leaves give receipts that the attacker cannot tell apart. A final receipt and
its leaves show:

- the public leaves: theorem statements, and definitions in full (a definition's body
  can contain proof terms, and these are shown);
- each leaf's axiom set;
- `iface_size`, `owner`, `uses` (with the module names of other owners), `kernels`,
  `note`, `env_root`, the image ID, `module`.

The receipt does not show the cycle or segment count: in RISC Zero 3.1 the claim of a
succinct receipt has no such field, its post-state is fixed, and the seal has a fixed
size. An owner who opens a module to another owner shows that owner its cone
(statements, and definitions in full) and the salted hashes of the rest. No leaf
commits to a proof, so no opening confirms a guess about one.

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
| Allowed axioms `Ax` | fixed by the format version, compiled into the image | `L.checkers` entry (`axioms`, which must equal the version's) |
| Guest dependencies and runtime | `SHA-256` of the guest's `Cargo.lock`; `risc0-zkvm` version | `L.checkers` entry |
| Guest toolchain | RISC Zero Rust toolchain version; digest of the build Docker image | `L.checkers` entry |
| Proof system | RISC Zero version; recursion control root | `L.checkers` entry; the verifier |
| Format version (`ce1`: CE, domains, `Ax`) | the domain prefix | `L.checkers` and `L.envs` entries (`format_version`); the verifier |
| Environment | `env_root`; Lean version and githash; exporter; Lake packages and `lake-manifest.json` hash; `checked_by`; the envbuild commit that computed `ax` | `L.envs` entry |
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
| `kernelsInImage` | none: a kernel is a parameter of the image |
| `userKinds` | only assumed declarations (`isAxiom`: axioms and statement forms), which `axiomsOK` and `fresh` already refuse; the rest (`unsafe`, `partial`, `Quot`, nested blocks) is not in the model, so the check is needed though the model does not show it |
| `kernelsAccept`'s kernel contract | `WellScoped` (K1), `BuiltinsStd` (K3), no assumed module declarations (K4), `axiomsOK` (K5), hypotheses of A6 and A7 |
| `notReserved` | over one list of built-in names for all images (`Params.builtins`): exact for one image, or for images whose kernels have the same built-ins. No attack: a tree has one image (`depsSameImage`); per-image lists in the model do not change the protocol |
| `configOK`, `listsOK` | in `VCheck`, not needed by the properties: a configuration `configOK` refuses makes `TrustedLists` (A4) false; `listsOK` makes a revocation mean the same to every verifier |
| statement-only environment openings | `Input.stmtOnly`; A9 is `Completes` in A7; each run is read in full (`fullMeaning`); that the bytes give the kernels `d` or `header(d)` is `Formats.envOpening_sound` |
| the interface, computed by the guest | layer 1: an input that `exportsIn`, `ifaceCone` and `coneClosed` make the cone of the exports; layer 2: computed (`Algorithms.cone`, sorted by name), the two cone checks then proved |
| `recent`'s `not_after`; `formats`' `axioms`; `allLeaves`' count and order | layer 2 (`Algorithms.verify`); the properties do not need them |
| `receiptOK` | A1: a receipt is a symbolic term made only by a run |
| `envListed`'s `env_require` | A4: listed environments are correct |
| format versions | the model is one version: `P`, `Good` and `GoodEnv` are its, A4 speaks of its entries only, and `formats` refuses the others |
| `allLeaves` | the root over the leaves, in order (`Tree.ofList`); count and order make the RFC 9162 root determine them, unless two inputs of the two trees collide (`Formats.root_inj`) |
| absence proofs | their result, `envDecl e n = none` (A4 makes `envDecl` a function) |
| `axiomsOK` fails closed on a name that resolves to nothing | layers 1 and 2 (`Check.axiomsOK`) |

Hashes are numbers, injective with disjoint ranges (A2), and trees are RFC 9162's: the
model checks the protocol's logic. `Formats/` checks the bytes: every encoding reads back
one way; each of the model's hash laws holds unless two named inputs collide; audit
paths and absence proofs are sound (`Formats/Paths.lean`); a statement form holds no
proof (`DeclForm.header_proof_free`); an environment opening gives the kernels `d` or
`header(d)` (`envOpening_sound`). `Link/` relates parts of the two (below).

**Results.** `receipts_valid` (P1, P2, P4); `verifier_sound` (P1 and P2 for an accepted
receipt); `published_true` (P1's last item, for any semantics satisfying A8);
`entries_proof_free`, `proofs_not_transmitted`, `openings_show_one_leaf` (by
construction; weaker than P3, which is not proved). For each check the properties use,
`Sanity/` has an attack without it; `Properties.lean` proves the properties without the
others; per-name `fresh` and per-source `openedClosed` each have an attack on the
narrower check. No `sorry`, only Lean's standard axioms. What each check is for, what is
not modelled, and what the model and the independent reviews found: `model/README.md`.

**Layers.** The model reads at three levels, each linked to the one above by a
refinement theorem: the properties (layer 0, `Properties.lean`); the strand space with
its checks (layer 1, `Protocol.lean`); and the roles as algorithms that run (layer 2,
`Algorithms/`): the guest `run` and the verifier `verify`. Whatever `run` commits,
layer 1's guest may commit, and whatever `verify` accepts, layer 1's verifier accepts, so
the properties hold for the algorithms (`Algorithms.system_sound`); an honest input is
committed (`Algorithms.run_complete`). The attacker exists only in layer 1. The formats
(`Formats/`) are layer 3. `Link/` has component lemmas toward reading layer 1 off them:
the bytes' root is layer 1's tree folded with SHA-256 (`Link.root_ofList_link`); a
declaration read from CE has `entry(d)`, `header(d)`, `names(d)` and only `refs(d)`; an
environment opening or absence proof that verifies gives what layer 1's `envOpened` and
`fresh` ask (`Link.envOpening_link`, `Link.envDecl_link`, `Link.fresh_link`). Not yet
composed: layer 1's `envDecl` read off a listed environment, `env_root` with the two
tree roots, a byte-level guest, dependency openings, leaf salts, the journal and the
verifier's inputs; and leaf order (the model sorts by name, the bytes by name hash). The code is layer 4: A5 is Phase 2, in which the Aeneas output
of `margin-core` must refine layer 2. Two things are below layer 2 and `margin-core`
implements them besides: `receiptOK` (layer 2 has A1's symbolic receipts), and the order
of lists, which layer 2 treats as sets: the encoder writes `kernels` and `uses` strictly
sorted by encoding, and the parser refuses an input whose `kernels` are not
(`Input.Canonical`).

## Decisions

| Decision | Why |
|---|---|
| One journal kind; a final receipt is a module with a public interface | one rule set; ready for public reuse later |
| `owner` is always a key hash; anonymous = a fresh key per build | no special case; a key per module would show the module count |
| `uses` lists "X by Y" for modules of other owners only | citation, not co-authorship; the owner's own module count stays private |
| One axiom rule: `ax(d) ⊆ Ax` for every user declaration; user declarations are never axioms (`userKinds`, K4) | the forbidden constants are axioms outside `Ax`; one rule for libraries and results; nanoda permits every axiom |
| No `unsafe` environment openings; no nested blocks in modules (`ce1`) | A4 can vouch only for checked declarations; nested blocks' names depend on the kernel's analysis |
| `Ax`, CE and every format fixed by a format version (`ce1`), in every domain; lists name each entry's version | an image that reads bytes differently, or allows other axioms, cannot be combined with roots and journals of another version |
| Every name a user declaration defines is proved absent from the environment, in every run | no shadowing of environment names; environment names in dependency leaves need no tags; built-in names stay the environment's |
| Environment root with a name tree, and both tree sizes committed | absence proofs must cover constructors and recursors; audit paths are checked against committed sizes |
| An inductive block is one declaration with several names | a type's meaning is fixed by its constructors: they must come from the same place |
| Built-in names of each kernel in its kernel ID; the image refuses those of all its kernels in user declarations | kernels compute on them without reading their declarations; every run of a tree refuses the same names |
| The guest closes environment and dependency openings (K1) | kernels trust the context they are given |
| Closure for each dependency a declaration is opened from | names are unique only within a run; diamonds must agree |
| Cones follow statements and definition values, never proofs; theorems opened statement-only | modular checking (each run checks its own proofs), proofs stay private; con-ron needs a mode for statement-only context (`docs/kernels.md`) |
| A cite approval names no citer | the openings decide who can cite; one signature per module |
| The guest computes the interface: exactly the cone of the module's own exports | no prover freedom. Not consent: a cite approval lets the citer publish any entry it was given |
| Statement-only environment openings carry the header bytes, which are hashed and given to the kernels | the kernels get exactly what the leaf binds |
| Formats defined in Lean (`Formats/`), the prose describes them | encodings proved to read back one way; A2 reduced to collisions among named inputs; the target `margin-core` refines |
| CE's bytes left to `margin-core`; the protocol fixes only its requirements | they depend on the exporter and the kernel interface; the refinement target should match the implementation's types |
| Every hash and signed message starts with its domain as a `str` (no bare tag bytes, so no RFC 9162 `0x00`/`0x01`) | one rule for domain separation, proved once; RFC 9162 keeps only the tree shape |
| Leaves sorted by name hash; the verifier recomputes the root from all public ones | positions and distinct names checked at once; a private leaf's index shows nothing of the run's order |
| Leaves commit `entry(d)` (with its kind), not `decl_hash(d)`; openings are entries; no leaf origin | no leaf commits to a proof; the kind is bound; an origin could be neither computed nor checked |
| A salt per private leaf | unopened leaves on audit paths confirm no guesses |
| Each dependency must have something opened from it (`depsUsed`) | citing needs the owner's openings, not only its receipt and approval |
| Owner approval checked in the guest, where the owner changes | nobody named without consent; one signature per build instead of one per run |
| Dependencies: same image and same `env_root` | simple; revisit for environment receipts |
| Two approval domains, `publish` and `cite` | the purpose is what the owner signs, not only a field of the journal; an approval for one purpose is never valid for the other |
| Kernel IDs with version, source commit, patch hash and configuration hash | trust and distrust exact kernel versions over time |
| `kernels` in the journal, as an intersection over the tree; the verifier's policy decides | distrusting a kernel needs no revocation |
| Trust lists signed as one manifest | an old environment list cannot be combined with a new checker list |
| Verifiers list non-environment names and never hide a subterm that mentions one | published definitions and instances change what a statement means, also through notation |
| Symbolic model on StrandsLean, receipts as `zk i j` without the witness as subterm | one framework now and for the stateful parts later |

## Possible extensions

Not designed; to add only if real developments need them.

- **Theorems exported with their proof**, for proofs that unfold a theorem of another
  module of the same owner. The owner marks the export; its leaf carries a flag, and the
  guest opens it in full only in runs with the same `owner` (other owners get its
  statement). `owner` is not authenticated in a module run (anyone can make one with any
  `owner`), so the guest would need the owner's approval first. What the proof mentions joins the cone under the usual rules.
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
