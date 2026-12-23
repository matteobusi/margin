# Protocol (draft)

Status: draft. `core/` and `shell/` implement it. The formats are not frozen.

This document uses ASD-STE100 (Simplified Technical English): short sentences, one
topic in each sentence, and one meaning for each word. Names in `code` font are the
names of formats, checks or Lean definitions.

## About this document

This document is the specification of the Margin protocol. `margin-core`
implements its checks, and a proof in Lean shows that this code obeys the model.

This specification comes from a symbolic model in Lean. The model also checks it. The
model is in `model/`, on branch `model/strands`. The section "Model" tells how the two agree.

The current implementation is legacy. This protocol does not keep compatibility with
it.

Each check of the guest and each check of the verifier has a name. For each check, the
model has a constructor with the same name. The table in "Model" gives the exceptions.

## Summary

Alice has a private Lean development. It proves a theorem `T` over Mathlib. Alice wants
to publish `T` as proved, but not her proofs. Bob has a private module that Alice uses.
Carol reads `T` and wants to know if she can trust it.

**What Alice and Bob do**

1. Alice chooses an environment: a release of Lean and Mathlib. Trust lists, signed by
   Margin, tell Carol that this environment is correct. Carol can also build the
   environment again herself, and compare.
2. Bob checks his module. A program (the guest) runs in a zkVM, a machine that proves
   what it computed. The guest gets the parts of Mathlib that the module uses, and
   Bob's declarations with their proofs. It does these steps:
   - it checks that each part of Mathlib is really in the environment;
   - it checks that the module does not redefine a Mathlib name;
   - it gives everything to one or more kernels (Lean checkers), and each kernel must
     accept the module;
   - it computes the axioms that each declaration uses, and refuses axioms that are
     not allowed (for example `sorryAx`);
   - it makes the interface of the module: the statements that Bob exports, and all
     that they mention. Proofs are never part of it.

   The zkVM gives Bob a receipt. The receipt shows a summary (the journal): a hash of
   the interface, the kernels, the environment and the owner. It does not show the
   proofs.
3. Bob lets Alice use his module. He signs a "cite" approval of his journal, and gives
   Alice the statements that she needs, with proof that they are in his interface.
4. Alice checks her module in the same way. The guest also checks Bob's receipt, Bob's
   approval, and that the statements from Bob are in Bob's interface. It trusts these
   statements, as Lean trusts imported files. Alice's journal names Bob's module.
5. Alice's last run is the final run. Its interface is public: it holds `T`. Alice
   signs a "publish" approval of her journal.

**What Carol does**

6. Carol runs the verifier on Alice's receipt and the published statements. The
   verifier checks the receipt, the trust lists (the guest, the environment, the
   kernels), Carol's kernel policy, and that the published statements are exactly the
   interface. It shows Carol each statement, its axioms, and each name in it that does
   not come from Mathlib.

**The guarantees that Margin gives**

- **Soundness.** If the verifier accepts, each published statement was checked by the
  kernels, over the environment, with only allowed axioms. If one kernel of Carol's
  policy is sound, each statement is true, with its names read as Carol reads them.
- **Approval.** Alice approved the publication. Bob approved the use of his module, and
  the journal names him.
- **Privacy.** Carol learns the published statements, the definitions that they use,
  their axioms, and a short list of facts (the kernels, the environment, the owners).
  She learns nothing about the proofs. Alice sees Bob's statements and definitions,
  never his proofs.
- **Composition.** These guarantees stay true over any number of modules and owners.

The sections after "Terms" give the details. "Properties" states the guarantees
exactly.

## Terms

Read these terms first. The other sections use them without explanation.

**Lean and its declarations**

- **Lean** is a proof assistant. A Lean development is a set of **modules** (files).
- A **declaration** adds one or more **names** to Lean. The kinds of declaration are:
  definition, theorem, opaque constant, axiom, inductive block and `Quot`.
- An **inductive block** is a declaration that defines types, with their constructors
  and recursors. (A block with no types can exist. The guest refuses it in modules.)
- A **statement** is the type of a declaration. A **proof** is the value of a theorem.
- A declaration **mentions** the names in its type and value. It **reaches** the names
  that it mentions, and, transitively, the names that their declarations mention.
- The **context** of a declaration is the set of declarations that a kernel has before
  it.
- An **axiom** is a declaration that Lean accepts without a check.
- An **environment** is a fixed set of declarations: a release of Lean and its packages
  (for example, Mathlib). A user module builds on one environment.
- A **kernel** is a program that checks declarations. Margin's image (see below) holds
  the kernels nanoda and con-ron. The default kernel policy uses only nanoda. Lean's C++ kernel checks
  environments when they are exported.
- The **statement form** of a theorem, a safe definition or a safe opaque constant is
  its name, universe parameters, type and kind, without its value. A kernel uses a
  statement form as an axiom: it does not check it. ("Safe": see "Declarations and
  names".)
- `Ax` is the set of allowed axioms: `propext`, `Quot.sound` and `Classical.choice`.
- **CE** is the canonical encoding of Lean's names and declarations (see "Formats").

**Proofs of computation**

- The **zkVM** is RISC Zero. It runs a program and makes a **receipt**. A **succinct**
  receipt has a fixed size, whatever the length of the run.
- An **image** is one build of a program for the zkVM. Its **image ID** identifies it.
- A **run** is one execution of an image on one input. 
- The **journal** `J` is the public output of a run.
- A **receipt** for image `I` and journal `J` shows that a run of `I` produced `J`. It
  shows nothing else about the input of the run. (This is assumption A1.)
- The **guest** is Margin's program in the zkVM. One run of the guest checks one module.

**Margin's parts**

- The **interface** of a run is the set of its declarations that other runs or readers
  can see. A Merkle tree commits it. Each declaration of the interface is one **leaf**.
- A **module run** has a **private** interface. Each leaf has a **salt**: random bytes
  that hide the content of the leaf. To see a leaf, a person needs an opening of it. The
  owner gives openings. A person who gets openings can give them to other persons.
- A **final run** has a **public** interface. Its leaves are published. 
- A **dependency** of a run is a module run that it builds on. To **cite** a module is
  to use it as a dependency. The **citer** is the owner of the run that cites it.
- The **prover** makes the input of a run and starts the run.
- The **cone** of a set of declarations is these declarations and, transitively, the
  declarations that they mention through their entries: types, the values of
  definitions and opaque constants, and constructor types. Never proofs (see
  "Interface").
- The **entry** of a declaration is what its leaf commits: the statement of a theorem,
  or all of a different declaration (see "Declarations and names").
- An **opening** shows the content of one leaf and proves that the leaf is in a tree.
- The **owner** is the holder of a signature key. The owner approves journals.
- An **approval** is a signature of the owner on a journal.
- The **verifier** is the program that a reader uses to check a final receipt.
- The **trust lists** are lists of images and environments, each with a status (for
  example `accepted` or `revoked`). They also hold the default kernel policy. Margin
  signs them with its **list key**. The list key also signs the Margin releases. The
  verifier reads the trust lists. Each message that the list key signs starts with its
  domain: `margin/lists/v2` for the trust lists, and `margin/release/v1` for a release
  (`str("margin/release/v1") ‖ SHA-256(SHA256SUMS)`). Thus a signature on a release is
  never a signature on trust lists.
- A **pinned entry** is an entry of the trust lists in the configuration of the
  verifier. The operator of the verifier computed its image ID or `env_root` again
  (from a new build of the image, or a new export of the environment). The verifier
  trusts it without a signature. To **pin** an entry is to put it there.
- The **verifier release** is the Margin release of the verifier program. It names the
  sources that the operator can use to compute an entry again.
- The **kernel policy** tells the verifier which kernels it trusts. The `env_require`
  policy tells the verifier which kernels must have checked the environment.

**Hashes and trees**

- `H` is SHA-256. A **digest** is the 32-byte result of `H`.
- A **domain** is a string at the start of the input of a hash or of a signed message.
  Different domains keep hashes of different kinds apart.
- A **Merkle tree** has leaves and one **root** digest. The root commits all the leaves.
- An **audit path** is the list of digests that connects one leaf to the root.

**Plan**

- **Phase 2** of the roadmap is the formal proof of the code. Aeneas translates the
  Rust code of `margin-core` into Lean. Then a proof shows that this code refines the
  model.

## Scope

This document specifies:

- the parties;
- the formats, to the byte. CE is the exception: this document gives only the
  requirements for CE (section "Formats");
- what the guest checks and what the verifier checks;
- what the guest guarantees to the kernels;
- the assumptions and the properties.

This document does not specify these items yet:

- State: the registry, revocation of owner keys, expiry of approvals, and challenge
  pages.
- Secrecy against the machines that the prover uses (the prover's computer, or the
  prover's cluster).
- Public reuse: other owners that build on published final receipts. Public reuse
  needs its own design session. Until then, the guest opens only private (module)
  interfaces.

## Three layers

Margin's guarantee has three layers. (These are not the three layers of the model, see
"Model".) Each layer has its own assumptions:

1. **The protocol**: the formats, the checks of the guest and the checks of the
   verifier. Assumptions A1–A6 apply (cryptography, a correct guest, trust lists).
2. **The kernel contract**. The guest guarantees properties of the declarations that it
   gives to a kernel (K1–K5). We trust the kernel to use them correctly (K6, A7).
   A bug in a kernel is outside the protocol. A guest that does not obey the contract
   has a protocol bug.
3. **What statements mean**: what a statement says depends only on the declarations of the names
   that it reaches (A8, A7). Listed environments are correct (A6).

## Parties

| Party | Has | We trust it for |
|---|---|---|
| Owner | an ML-DSA-87 key pair `(sk, pk)`; `owner = H_{ce1/owner/ml-dsa-87}(pk)` | nothing (it can be malicious) |
| Prover | a development `D` (private); the receipts of the modules that it uses | nothing for soundness. The prover has `D` in clear: Margin does not protect `D` from the prover or from the machines that it uses (see "Scope"). Margin keeps the proofs of `D` secret from readers and citers (P6) |
| Guest `I` | nothing; it runs on any input | the correctness of its code (A4; Phase 2 of the roadmap) |
| Verifier | trust lists `L` (signed by Margin's list key), or none; pinned entries; a kernel policy | its own code |
| Attacker | all public receipts, interfaces and journals; its own keys and images | — |

Usually the owner and the prover are the same person. They are different when the
prover is a cluster that the owner pays.

A receipt for image `I` and journal `J` exists only if a run of `I` produced `J` (A1).
Thus the attacker can make receipts only for journals that the guest accepts, or for
images of the attacker.

## Formats

Lean definitions in `model/MarginModel/Concrete/Formats/` (branch `model/strands`) define the
formats. This section describes them. If this section and the Lean are different, the
Lean is the specification. This includes the normative parts of
`Formats/Draft/CE.lean`: `Expr.refs`, `Decl.refs`, `Decl.assumed`, `Decl.safe` and `Decl.names` (see
"CE" below).

These rules are not in the Lean. They are normative too:

- the maximum of `uvar` (below);
- CE holds all that a kernel checks, in the form that a kernel receives it ("CE");
- the sort order of the leaves of the declaration tree, the name tree and the
  interfaces, by name hash;
- the limit of fewer than `2^32` interface leaves;
- the sort order of `patches` and of the built-in names in a kernel ID, and the text
  form of a kernel ID;
- the plain SHA-256 hashes of files ("Domains");
- the ML-DSA-87 parameters of approvals: FIPS 204, pure, empty context ("Approvals");
- the JSON format of the trust lists (`docs/trust-lists-v2.md`);
- the serialization of the RISC Zero `Receipt` ("Verification").

The encoders of `margin-core` give the bytes of the Lean formats. This is proved for the hash
inputs of a run (`MarginCore.real_correct`). `margin-core` has no parsers: it encodes again
each value that it hashes or compares. Thus a reader of bytes is not trusted.

**Basic encodings**

- `H` is SHA-256. `‖` is concatenation.
- `u8` is one byte.
- `u32` is 4 bytes, little-endian.
- `uvar` is unsigned LEB128, in the shortest form. Its maximum is `2^64 − 1`. (The
  `uvar` of the Lean has no maximum.)
- `str` is the length in bytes of the UTF-8 text (as `uvar`), then the bytes. The bytes
  must be valid UTF-8.
- `list` is the count of elements (as `uvar`), then the elements.
- `bool` is one byte: `0x00` (false) or `0x01` (true).
- `option` is `0x00` (none), or `0x01` then the value.
- A 32-byte digest is its 32 bytes.
- The order of byte strings is lexicographic. A proper prefix comes first.

**CE**

`CE` is the canonical encoding of Lean's names and declarations. The bytes of CE are a
draft (`Formats/Draft/CE.lean`), and `margin-core` uses this draft. A natural number of a
literal is a `list u8`: its digits in base 256, low first, with no zero at the end.

The protocol fixes only the requirements for CE. These are `DeclForm` in
`Formats/Hash.lean`, with its laws:

- The encodings of names and declarations read back in one way only.
- A term is a table of nodes. Each different subterm is one node, and a node names its
  children by their places. Children come before their parents. The nodes strictly
  increase: by height, then by their bytes. Each node but the last is a child. Thus a
  term has one table only. The statement and the body have separate tables. The guest
  refuses other tables.
- A term has no names of bound variables and no binder kinds.
- CE holds all that a kernel checks, in the form that a kernel receives it. CE holds
  no recursors, because kernels make them.
- CE has a statement form for `header(d)`. The key, the universe parameters, the type
  and the kind (theorem, definition or opaque) of `d` **determine the statement form**.
  Thus it holds no value and no proof. It is not the encoding of a full declaration. The
  header of a statement form is the statement form itself.
- `key(d)`, `names(d)`, `refs(d)`, `header(d)` and `entry(d)` are functions of `d`, as
  the subsection "Declarations and names" defines them.
- `header(d)` and `entry(d)` keep the key, the names and the kind of `d`.
- If `names(d)` is not empty, its first name is `key(d)`.
- The guest computes `names(d)` only for a user declaration or the entry of a
  dependency. It never computes it for a nested block. For an environment opening, the
  guest uses the list that the declaration leaf commits (A6).
- These functions must be exactly as in `Formats/Draft/CE.lean`:
  - `refs(d)` must be exactly `Decl.refs`, with `Expr.refs` for each term;
  - the set of assumed declarations (axioms and statement forms) must be exactly
    `Decl.assumed`;
  - the set of safe declarations must be exactly `Decl.safe`;
  - `names(d)` of a declaration that is not a nested block must be exactly
    `Decl.names`.

  These functions are normative because they are about Lean's syntax trees, not about
  bytes. Without them, the laws would permit a `refs` that is always empty. With that
  `refs`, each closure check would always be true, and thus it would check nothing. The
  laws would also permit an axiom that `ax` does not count, or an unsafe declaration
  that the guest takes as safe.

`Formats/Draft/CE.lean` is an example of a CE that obeys these requirements. Its bytes
are not normative.

**Versions**

- Each domain starts with the format version, `ce1`.
- When the bytes of CE are fixed, they are part of `ce1`.
- A change to the bytes of CE, or to any other format in this document, makes a new
  version with new domains (`ce2/…`). Thus a hash, root or signed message of one
  version is not valid in a different version.
- `Ax` (the allowed axioms) is also part of the version. Owner IDs and approvals are
  also part of it. Thus each new version gives each owner a new ID. This is
  intentional.
- The rules are also part of the version: the checks of "Run" and "Verification", the
  kernel contract, and what A6 requires of an image. A change to the rules that changes
  what an accepted receipt means is a new version, with new domains. This is true also
  if no encoding changes.
- There is one exception: the domain of the trust lists, `margin/lists/v2`. The lists
  hold entries of more than one version.
- **Protocol v1** is `ce1` with the lists of `margin/lists/v2`.
- `ce1` is the version that this document specifies. It becomes frozen when v1 is
  released. Until then, it can change without a new name.
- The legacy code and the releases up to 0.0.9 hash `ce1/…` domains without the length
  prefix. They are not `ce1` in the sense of this document. Thus:
  - a list must not hold their roots or images as `format_version: "ce1"`;
  - a list signed before the v1 release must not hold a `ce1` entry.

**Domains**

- **Each hash has a domain.** The guest and the verifier compute or check hashes of
  protocol data only in this form: `H_dom(x) = H(str(dom) ‖ x)`.
- Each signed message starts with its domain in the same form.
- The domains are different strings. Thus hashes of different kinds are different,
  unless their two inputs collide.
- Exception: hashes that only identify files are plain SHA-256. Examples are the file
  hashes of the trust lists and `guest_lock`.

**Parsers**

Each encoding reads back in one way only. An encoding, followed by any bytes, determines
the value and the bytes after it (`Codec.unamb`). A parser of untrusted bytes needs this
property. This property also makes hashes injective.

A parser accepts exactly the encodings of canonical values (`Parses`, with the
`Canonical` of each format). It refuses all other bytes. It never changes them to a
canonical form. For example:

- a journal is `CE(J)` with no bytes after it;
- `public` is `0` or `1`;
- `uvar` is in the shortest form;
- sorted lists are strictly sorted (thus they have no duplicates);
- in the input of a run (`Input.Canonical`): the dependencies, the exports, and the
  dependencies of each opening are distinct, and the axiom sets of the openings are
  strictly sorted.

For these formats, each hash assumption of the model (A5) is true unless two of the
hashed inputs collide. Each theorem names these inputs (`CollisionIn`,
`Formats/Hash.lean`). Audit paths and absence proofs are sound in the same sense
(`Formats/Paths.lean`).

**Conformance vectors**

`Formats/Vectors.lean` has conformance vectors. Lean's kernel checks them. They give:

- the exact bytes for small values;
- the bytes that each domain hashes, for given input digests (all domains except the
  domain of the trust lists). The SHA-256 computation itself is the job of the library;
- the RFC 9162 tree shapes;
- a journal and its approval messages.

An implementation must make the same bytes.

### Declarations and names

- `names(d)` is the list of names that declaration `d` adds to an environment. They are
  exactly the names that Lean's kernel adds, in the same order:
  - the name of `d`;
  - for `Quot`: `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`;
  - for an inductive block: its types, then the constructors of each type, then the
    recursor `T.rec` of each type.

  `key(d)` is the first name of `names(d)`.
- **Nested blocks.** The auxiliary recursors of a nested block depend on the analysis of
  the kernel. Thus, in `ce1`, the guest refuses nested blocks in modules (`userKinds`).
  For a nested block of the environment, `names(d)` includes the auxiliary recursors
  `T.rec_1`, …, as Lean's kernel added them at export. The guest does not compute them.
  It takes `names(d)` from the opening. The leaf of the declaration tree commits this
  list.
- Each rule about names in the sections after this one applies to each name in
  `names(d)`. `key(d)`
  only puts leaves in order and identifies them.
- A declaration `d` *defines* `n` if `n` is in `names(d)`.
- An inductive block is one declaration. It is opened, published and resolved as one
  unit.
- `refs(d)` is the set of names that `d` mentions in its type, value and proof:
  - each constant;
  - the structure of each projection (`proj`);
  - `Nat` for a natural-number literal, and `String` for a string literal. (Kernels
    expand literals into names. These names are environment names, A6.)

  For an inductive block, `refs(d)` holds the names in its types and in its
  constructor types.

  For an inductive block, `refs(d)` does not hold the names that the block defines. For
  `Quot`, `refs(d)` is `Eq`. CE does not hold the field `all` of a definition (its
  mutual siblings): kernels do not use it, and it can hold private names. (Lean's kernel refuses a
  declaration that is not a block and mentions its own name.)
- **Safe.** A definition is safe if its safety is `safe` (not `unsafe` and not
  `partial`). A declaration of a different kind is safe if it does not have the mark
  `unsafe`. Lean's kernel never lets a safe declaration mention an unsafe or partial
  declaration.
- `header(d)` is the statement form of `d` (name, universe parameters, type, kind) if
  `d` is a theorem, a safe definition or a safe opaque constant. Otherwise `header(d)`
  is `d`. A kernel uses a statement form as an axiom (it does not check it).
- `entry(d)` is `header(d)` if `d` is a theorem. Otherwise `entry(d)` is `d`. Leaves
  commit entries. Dependency openings are entries. Thus a dependency opening shows the
  statement of a theorem, and all of a different declaration.
- `ax(d)` is the set of axioms that `d` depends on, through types, values and proofs,
  transitively. If `d` is an axiom or a statement form, `ax(d)` also holds `d`, because
  the kernel accepts both without a check. `ax(d)` is strictly sorted by the bytes of
  `CE(n)`.
- The hashes of names and declarations are:
  - `name_hash(n) = H_{ce1/name}(CE(n))`;
  - `decl_hash(d) = H_{ce1/decl}(CE(d))`;
  - `axioms_hash(A) = H_{ce1/axioms}(CE(A))`;
  - `names_hash(d) = H_{ce1/names}(CE(names(d)))`.

### Environment root

An environment has two Merkle trees. Their shape is the shape of RFC 9162:

- A tree of `n ≥ 2` leaves divides at the largest power of two that is less than `n`
  (RFC 9162, §2.1.1).
- An interior node is `H_{ce1/node}(l ‖ r)`.
- The root of a tree with no leaves is `H_{ce1/empty}()`.
- The root of a tree with one leaf is the hash of that leaf.
- Digests are compared as 256-bit big-endian numbers (byte by byte).

The two trees are:

- The **declaration tree**. It has one leaf for each declaration. The leaves are sorted
  by `name_hash(key(d))`, in strictly ascending order (keys are unique). A leaf is:
  `H_{ce1/leaf/env-decl}(name_hash(key(d)) ‖ decl_hash(header(d)) ‖ decl_hash(d) ‖ axioms_hash(ax(d)) ‖ names_hash(d))`.
- The **name tree**. It has one leaf for each name `n` in `names(d)` of each
  declaration. The leaves are sorted by `name_hash(n)`, in strictly ascending order. A leaf is:
  `H_{ce1/leaf/env-name}(name_hash(n) ‖ name_hash(key(d)))`.

The environment root is:

`env_root = H_{ce1/env-root}(decl_root ‖ uvar decl_count ‖ name_root ‖ uvar name_count)`.

The root commits the sizes of the two trees. Thus the guest checks audit paths against
these sizes.

The name tree lets the guest prove that the environment does **not** define a name. This
includes constructors and recursors.

**Audit path.** An audit path is `(index: uvar, size: uvar, siblings: list of 32 bytes)`.
The guest verifies it as RFC 9162, §2.1.3.2 specifies, with Margin's node hash
(`climbFrom` in `Formats/Hash.lean`). `size` must be equal to the committed size, and
`index` must be less than `size`.

**Absence proof.** An absence proof shows that `env_root` does not define name `n`
(`Absent` in `Formats/Hash.lean`):

1. The run gives `decl_root`, `decl_count`, `name_root` and `name_count` one time. The
   guest checks them against `env_root`.
2. Then, for each name `n`, the run gives one of these:
   - two leaves of the name tree, `(name hash, key hash, path)`, at indices `i` and
     `i + 1`, with `h_i < name_hash(n) < h_{i+1}`;
   - only the first leaf (index `0`), if `name_hash(n) < h_0`;
   - only the last leaf (index `name_count − 1`), if `name_hash(n)` is more than the
     hash of that leaf;
   - nothing, if `name_count = 0` and `name_root = H_{ce1/empty}()`.

### Openings

**Environment opening** (`EnvOpening`). An environment opening gives a declaration `d`
of the declaration tree, with `ax(d)`, `names(d)` and its audit path. It has one of two
forms. Its first byte is `0` for `full` and `1` for `stmt`:

- `full(d)`: all of `d`;
- `stmt(h, decl_hash(d))`: the bytes `h` of `header(d)`, and `decl_hash(d)`. This form
  is permitted only for a theorem, a safe definition or a safe opaque constant.

The guest does these steps:

1. It computes the leaf from the hash of `h` and the given `decl_hash(d)`. It checks
   the leaf against `env_root` with the audit path.
2. It gives the kernels `d` or `h`. It never gives a declaration that it did not hash.
3. It uses the names that it got in the opening. The leaf commits these names.

Thus the kernels get `d` or `header(d)`, with `ax(d)` and `names(d)` (`envOpening_sound`).

**Dependency opening** (`DepOpening`). A dependency opening is a leaf of the interface
of a dependency. The owner gives it to a citer. It gives:

- `entry(d)`: the statement of a theorem, or all of a different declaration;
- `ax(d)`;
- the salt of the leaf and its audit path.

In the input of a run, an opening (`Opened`) holds `entry(d)` and `ax(d)` one time. It
has one `Source` for each dependency that it is opened from (see "Diamonds"). A `Source`
holds the index of the dependency in `deps`, the salt of the leaf and its audit path.

Leaves commit entries. Thus:

- the kind of a declaration cannot change;
- a definition cannot be opened without its body;
- proofs never go out from their owner, and no leaf commits a proof.

Openings go from one owner to a different owner. Thus `Formats/Hash.lean` fixes their
bytes.

### Interface leaves

Each interface (private or public) has one leaf for each declaration of the interface:

- The leaves are sorted, in strictly ascending order. Thus no declaration occurs two
  times, and an index shows nothing about the order of the run. The sort key is:
  - for a public interface: `name_hash(key(d))`. The verifier can compute it;
  - for a private interface: `o(d)` (see below). It depends on the secret `salt`.
- There are fewer than `2^32` leaves.

Let `e = entry(d)`. A **private** interface (module run) has these leaves:

```
o(d)    = H_{ce1/leaf-order}(salt ‖ name_hash(key(d)))
s_i     = H_{ce1/leaf-salt}(salt ‖ u32 i)
leaf_i  = H_{ce1/leaf/private}(s_i ‖ name_hash(key(d)) ‖ decl_hash(e) ‖ axioms_hash(ax(d)))
```

- `salt` is 32 random bytes. The owner chooses it. It must be **new for each module
  run**.
- The owner keeps the salt with the journal of that run, to open its leaves later.
- An opening shows `s_i`. It never shows `salt` or `o(d)`.
- An opening shows the index of its leaf. The order `o(d)` makes this index random for a
  person without `salt`. If the order were `name_hash(key(d))`, the name of a hidden leaf
  would be between the names of its opened neighbours. A person with a list of possible
  names could then exclude most of them.
- Each leaf has its own salt. Thus the hashes of unopened leaves on an audit path
  confirm no guess about these leaves.
- Do not use the same salt in two runs. If you do, leaf `i` of the later run gets the
  salt of leaf `i` of the earlier run. Then a person who had that opening can confirm
  guesses about the new leaf.

A **public** interface (final run) has these leaves:

```
leaf = H_{ce1/leaf/public}(name_hash(key(d)) ‖ decl_hash(e) ‖ axioms_hash(ax(d)))
```

- A leaf depends on the statement of a theorem. It never depends on its proof.
- A public leaf has no salt, because the leaves are published.
- A leaf does not tell which owner declared it. `uses` lists the modules of other
  owners. It does not tell who declared which leaf.

### Journal

`CE(J)` is what the receipt commits. It is the magic `"MJ1"`, then the fields in the
order of this table (`Formats/Journal.lean`). A sorted list is sorted by the encodings
of its elements, as bytes.

| Field | Encoding | Meaning |
|---|---|---|
| `self_id` | 32 bytes | the image that this run required of its dependencies. The verifier requires that it is the image of the receipt |
| `kernels` | `list` of kernel IDs, strictly sorted by encoding | the kernels that accepted each run of the tree |
| `env_root` | 32 bytes | the environment |
| `owner` | 32 bytes | the hash of the owner's public key (for an anonymous owner: a new key) |
| `uses` | `list` of `(32 bytes, str, 32 bytes)`, strictly sorted by encoding | `(iface_root, module, owner)` of each module in the tree whose owner is not `owner` |
| `module` | `str` | the Lean module name (for information only) |
| `public` | `u8` (0 or 1) | final run (published interface) or module run |
| `note` | `str` | a text from the owner. It is public, and the approval covers it. It is empty if there is no text |
| `iface_root` | 32 bytes | the root of the interface |
| `iface_size` | `uvar` | the number of leaves |

**`uses`.** For each dependency `d`, take `d.uses`. If `d.owner ≠ owner`, add
`(d.iface_root, d.module, d.owner)`. `uses` is the union of these, without the entries
whose owner is `owner`. `uses` does not list modules of the same owner. Thus their
count stays private.

**Kernel ID.** A kernel ID is `(name: str, version: str, source: 20 bytes, patches: 32
bytes, config: 32 bytes)`, encoded in this order:

- `name`, `version` and `source` are the upstream name, the release and the git commit.
- `patches = H_{ce1/kernel-patches}(list of (str file name, list u8 contents))` is the
  hash of Margin's patches. The list is strictly sorted by the UTF-8 bytes of the file
  name. If there are no patches, `patches` is 32 zero bytes.
- `config = H_{ce1/kernel-config}(list u8 configuration ‖ list str built-in names)`
  (`Formats/Journal.lean`). It holds:
  - the configuration of the kernel, as it is compiled into the image (for nanoda: its
    JSON configuration);
  - the built-in names of the kernel (K3), in Lean's text form, strictly sorted by
    UTF-8 bytes. The text form only identifies the kernel. The guest compares names as
    CE names.

The text form of a kernel ID is `name@version/source/patches/config`. Each hash is in
lowercase hexadecimal. `name` and `version` do not contain `@` or `/`.

`source` is a git commit (SHA-1). If an upstream project changes to SHA-256 commits, a
new version is necessary. The `source` commit does not fix the code. The image fixes
it: the image is a reproducible build, and A6 vouches for it.

The adapter that connects the guest to a kernel is part of the image. It is not part of
the kernel ID. A4 covers its correctness.

### Approvals

An approval of journal `J` for a purpose is `(pk, sig)`:

- `sig = ML-DSA-87.sign(sk, str(domain) ‖ journal_hash(J))` (FIPS 204, pure, empty
  context);
- `journal_hash(J) = H_{ce1/journal}(CE(J))`;
- `H_{ce1/owner/ml-dsa-87}(pk)` must be equal to the owner that the guest checks it
  against. `pk` is 2592 bytes.

There are two purposes. Each purpose has its own domain:

- `"ce1/publish/v1"`: the owner publishes a final `J` (`finalApproval`).
- `"ce1/cite/v1"`: the owner lets a different owner build on a module `J`
  (`depApprovals`).

The `public` field of the journal already shows the purpose. But the domain makes the
purpose part of what the owner signs. Thus:

- the guest never accepts an approval for one purpose as an approval for the other
  purpose, also if the guest reads `public` incorrectly;
- a signature tool can show the owner which purpose it signs.

Trust lists use `margin/lists/v2`. A list key is never an owner key.

Owner keys for `ce1` are new keys. Do not use a key that signed something in the legacy
protocol (authorship claims). Thus no legacy signature can be read as an approval.

## Run

One run of guest `I` checks one module.

**Private input:**

- `env_root`, with `decl_root`, `name_root` and their counts; the environment openings;
  the absence proofs;
- the journals of the dependencies (`deps`), and the dependency openings. The receipts
  of the dependencies are assumptions of the zkVM run: `env::verify` (in `depReceipts`)
  uses them;
- `self_id` and `module`;
- the user declarations of the module, in dependency order;
- `kernels`: the kernels to run, by kernel ID;
- `exports` (the guest computes the interface from them); `public`; `owner`; `note`;
  and, in a module run, `salt`;
- the approvals:
  - in a final run, the owner's approval of the `J` of this run;
  - for each dependency whose owner is not `owner`, the approval of `J_dep` by that
    owner.

The bytes of the input are `Input` in `Formats/Input.lean`. Only the prover makes the
input, and only the guest reads it. Each check operates on parsed values. Thus the input
format is not a trust boundary.

**Checks.** The guest commits `J` only if all checks are true. Each name is a
constructor of `Check` in the model, with the exceptions in the table of "Model".

1. Environment.
   - `envOpened`: each environment opening is on `env_root` (it has a path in the
     declaration tree). Each environment opening is safe. Thus a run never needs an
     unsafe or partial declaration. A statement-only opening must be of a theorem, a
     safe definition or a safe opaque constant. The kernels get its header bytes, as an
     axiom with that name, universe parameters and type.
   - `envClosed`: the environment openings are in dependency order. Each opening
     mentions only names that earlier openings define, or that it defines itself.
2. Dependencies.
   - `depReceipts`: the receipt of each dependency verifies
     (`env::verify(self_id, J_dep)`).
   - `depsSameImage`: `J_dep.self_id = self_id`.
   - `depsSameEnv`: `J_dep.env_root = env_root`.
   - `depsPrivate`: `J_dep.public = false` (until public reuse has a design).
   - `openedOnRoot`: each dependency opening is opened from one or more dependencies.
     It is a leaf of each dependency that it is opened from. All these leaves have the
     same entry and the same `ax(d)`. (An opening with no dependency would give the
     kernels a declaration that nobody checked.)
   - `openedClosed`: the dependency openings are in dependency order. Also, for each
     opening `o` and each dependency `D` that `o` is opened from, each name in `refs(o)`
     has one of these properties:
     - an environment opening defines it;
     - `o` itself defines it;
     - an earlier opening, also opened from `D`, defines it.

     `refs(o)` is about what is opened. The entry of a theorem mentions only its
     statement.
   - `depsUsed`: the run opens one or more leaves from each dependency. Thus a dependency in
     `uses` is one that the run built on. To cite a module, a run needs the openings of
     its owner.
3. Names.
   - `fresh`: each name in `names(d)` of each user declaration has an absence proof
     against `env_root`.
   - `notReserved`: no name in `names(d)` of a user declaration is a built-in name of a
     kernel in the image (K3). The guest compares names as CE names. The built-in names
     of an image are fixed with the image. Thus each run of a tree refuses the same
     names.
   - `namesUnique`: the names in `names(d)` of all environment openings, dependency
     openings and user declarations, together, have no repetition.
4. Declarations.
   - `userKinds`: each user declaration is one of these: a definition, a theorem, an
     opaque constant, or an inductive block with one or more types. It must be complete
     and safe. Thus the guest refuses:
     - axioms and statement forms;
     - `Quot`;
     - `unsafe` and `partial` declarations;
     - nested inductive blocks (their names depend on the analysis of the kernel).

     Nanoda runs with all axioms permitted, and a kernel uses a statement form as an
     axiom. Thus this check refuses them. `axiomsOK` and `fresh` also refuse them: the
     name of such a declaration is in its own `ax`, and the names in `Ax` are
     environment names.
5. Kernels.
   - `kernelsInImage`: each kernel in `kernels` is compiled into the image.
   - `kernelsAccept`: each kernel in `kernels` accepts each user declaration, in order,
     after the environment openings and the dependency openings.
6. Axioms.
   - `axiomsOK`: for each user declaration `d`, the guest computes `ax(d)` from the
     `ax` of the declarations that `d` mentions:
     - for an environment or dependency declaration: its committed `ax`. (A theorem of a
       dependency is opened as a statement form. It adds its committed `ax`, not its own
       name.);
     - for an earlier user declaration: its computed `ax`;
     - `d` itself, if `d` is an axiom or a statement form (`userKinds` refuses these).

     If `d` mentions a name that the context, an earlier user declaration or `d`
     itself does not define, the guest refuses the run. The guest records `ax(d)`. It requires
     `ax(d) ⊆ Ax`. `Ax` is the set of allowed axioms of the version: `propext`,
     `Quot.sound` and `Classical.choice`. `sorryAx`, `Lean.ofReduceBool`,
     `Lean.ofReduceNat` and `Lean.trustCompiler` are axioms that are not in `Ax`. Thus a
     list of forbidden axioms is not necessary.
7. Interface. The guest computes the interface. The interface is the cone of `exports`
   (see "Interface") over the declarations of the run. It sorts the leaves as
   "Interface leaves" specifies. For each export, a user declaration must define
   it. If not, the guest refuses the run. If the interface has `2^32` or more leaves,
   the guest refuses the run. The model gives the result by its properties:
   - `exportsIn`: for each export, a user declaration of the run defines it, and the
     export is in the interface;
   - `ifaceCone`: each declaration of the interface is in the cone of the exports;
   - `coneClosed`: for each name in `refs(entry(d))` of an interface declaration `d`:
     if a declaration of the run defines the name, that declaration is in the
     interface;
   - `coneEnv`: each other name in `refs(entry(d))` is an environment name.
8. Journal. The guest makes `J` as "Journal" specifies, with
   `J.kernels = kernels ∩ ⋂ J_dep.kernels`.
   - `kernelsNonempty`: `J.kernels` is not empty. (The run stops early, because no
     kernel policy can accept the receipt.)
9. Approvals, where the owner changes.
   - `depApprovals`: for each dependency `D` with `D.owner ≠ owner`, there is an
     approval of `J_D` by `D.owner`, in the `cite` domain.
   - `finalApproval`: in a final run, there is an approval of `J` by `owner`, in the
     `publish` domain.

   A module run whose dependencies all have its owner checks no signature.
10. The guest commits `J`.

## Interface

The interface is the **cone** of `exports`. The cone holds:

- the exported declarations;
- transitively, the declarations whose names `refs(entry(d))` mentions, through the
  dependencies.

The cone stops only at the environment. `refs(entry(d))` holds the names in the type.
If `d` is not a theorem, `refs(entry(d))` also holds other names:

- for a definition or an opaque constant: the names in the value;
- for an inductive block: the names in the constructor types.

| | Private (module run) | Public (final run) |
|---|---|---|
| follows | `refs(entry(d))` | `refs(entry(d))` |
| leaves | salted entries | entries without salt |
| opened by | the later runs of the owner, and runs of owners that it approves | nobody: final receipts are not dependencies |

Both cones follow statements and definition values. They never follow proofs. A
dependent run needs the statement of a theorem, not its proof. It needs the
definitions that the statement mentions, in full, to compute with them.

A declaration that is not in the cone stays private, for example a lemma that only
proofs use. Dependent runs cannot use it.

A module run checks its own proofs. It trusts the statements that it opens, as Lean
trusts imported files. The model proves that this is sound (A7, P8).

**Proofs across modules.** A kernel can unfold theorems. For example, `decide` on a
function defined by well-founded recursion unfolds theorems. A proof that unfolds a
theorem of a different module does not check, because the run opens that theorem as its
statement. Put such a proof in the same module as the theorem that it unfolds.

An owner can want one kernel to check a full development from the environment up (for
example, con-ron's theorem alone, with no composition argument). Then the owner checks
the development as one module run.

**Closure across runs.** Names are unique in a run. They are not unique across runs:
two dependencies can each declare an `x`.

`openedClosed` makes each name mean, in the run, what it meant in the run that checked
the declaration. A name of an opened declaration is one of these:

- an environment name. Then it was an environment name in the run of the dependency
  too, because that run proved each name that it defined absent from `env_root`;
- a name that the run opens from the same dependency.

Without `openedClosed`, a run could open `d := x` and `L : d = 0` from `A`, and
`x := 1` from `B`. The kernels trust openings. Thus they would accept `False` from `L`.

**Diamonds.** A declaration can be in the interfaces of more than one dependency. Then
the run opens it one time, with an audit path in each interface. `openedClosed` is true
for each of these dependencies. Thus the run also opens all that the declaration
mentions, transitively, from each of them: the dependencies agree on it.

If the guest checked closure for only one dependency, a run could open `x := y` from `A`
and `B`, and take `y` from `B` only. But `A`'s `L : x = 0` was checked with `A`'s `y`.

**Consent.** An owner's `cite` approval of `J_d` has these effects:

- Each person to whom the owner gives openings can build on `d`.
- That person can **publish each entry that it got**: statements, and definitions in
  full. Never proofs.

The rule "the interface is the cone of the citer's own exports" does not limit this.
The citer writes its exports (`def w := L` puts `L` in the cone). A leaf does not tell
which owner declared it. `uses` names the cited owners.

Thus an owner must give openings only to persons that it would let publish them.

The approval does not name who can cite. A run must open one or more leaves from each
dependency (`depsUsed`). Thus a citer needs openings, and only the owner has them. A
person who gets openings can give them to others, with the right to cite (see "Possible
extensions"). Without `depsUsed`, each person who has the receipt of `J_d` and the
approval could list `d` in `uses`.

## Verification

`V(L, receipt, leaves)` accepts `J` if, and only if, all checks are true. Each name is a
constructor of `VCheck` in the model, with the exceptions in the table of "Model".

The inputs of the verifier are:

- `receipt`: RISC Zero's `Receipt`, serialized as the release in the entry of the image
  (`risc0.version`) serializes it;
- `leaves`: `CE(list PubLeaf)` (`Formats/Hash.lean`);
- `EnvNames`, to mark names (see below): the tree roots and sizes of the environment,
  and its name tree. The verifier checks them against `env_root` (`Formats/Input.lean`);
- the trust lists `L` and their signature (with `--recheck`, `L` is only build data,
  see below);
- its configuration: Margin's list public key, its pinned entries, the minimum
  `sequence`, and its policies.

The **trusted entries** are the pinned entries, and the entries of `L` if the verifier
uses `L`. A pinned entry replaces the entry of `L` for the same image or environment
root. Thus each image and each root has one trusted entry at most. (In the model:
`Policy.images` and `Policy.envs`.)

An owner gives a citer a `Citation`: the journal of the module, its receipt, the `cite`
approval and the openings.

The checks are:

1. `configOK`: the configuration of the verifier has a kernel policy and an
   `env_require` policy. Each policy has one or more clauses, and no clause is empty.
2. `listsOK`: if the verifier uses `L`, `L` names each image and each environment root
   one time at most. The pinned entries also name each one time at most.
3. `signed`: if the verifier uses `L`, Margin's list key signed the manifest of `L`.
4. `recent`: if the verifier uses `L`, the `sequence` of the manifest is equal to or
   more than the minimum of the verifier, and the current time is before the
   `not_after` of the manifest (strictly).
5. `receiptOK`: the receipt is succinct. It verifies against image `I`, with the control
   root of the entry of `I`. Its claim has exit code `Halted(0)` and no unresolved
   assumptions. (The guest's `env::verify` of a dependency asserts the same, and the
   final receipt resolves all assumptions.)
6. `imageListed`: a trusted entry has image `I`, with status `accepted` or
   `superseded`. Also, no pinned entry and no entry of `L` revokes `I`. This applies
   also when the verifier does not use `L`: a revocation can only cause a refusal.
7. `isPublic`: `J.public = true`. The verifier never accepts a module receipt alone.
8. `selfId`: `J.self_id = I`.
9. `kernelsListed`: a trusted entry of `I` lists each kernel in `J.kernels`.
10. `policy`: `J.kernels` satisfies the kernel policy: for each clause, one of its
    kernels is in `J.kernels`.
11. `envListed`: a trusted entry has `J.env_root`, with status `accepted` or
    `superseded`. Its `checked_by` satisfies the `env_require` policy. Also, no pinned
    entry and no entry of `L` revokes `J.env_root` (as in 6). If the entry of `I` or of
    `J.env_root` is pinned, the pair (`I`, `J.env_root`) is in the `pairs` of the
    configuration: the operator tested it for nested blocks (A6, rule 4).
12. `formats`: the trusted entries of `I` and of `J.env_root` have one format version, and the
    verifier implements that version (`V.format` in the model: one verification, one
    version). The `axioms` of `I` are the `Ax` of that version. A6 vouches for an entry
    only for its own version. For example, a `ce1` image reads an environment that is
    correct for `ce2` with the CE and `Ax` of `ce1`.
13. `allLeaves`: `leaves` are `J.iface_size` public leaves, sorted by name hash, strictly
    increasing. Their RFC 9162 root is `J.iface_root`. (A root over a fixed count
    determines its leaves: `Formats.root_inj`.)

The verifier chooses the kernel policy. The policy is an allow-list of exact kernel IDs,
in clauses. All clauses must be true (`docs/trust-lists-v2.md`). The default kernel policy is
part of the signed lists. If the verifier does not use `L`, the policies come from the
command line or from the defaults in the verifier release. They never come from a list
without a signature.

**Pinned entries and `--recheck`.** A verifier can choose not to trust Margin's list
key. The operator of the verifier can compute an entry again, and pin it:

- **Image.** The operator builds a guest that the verifier release names, and compares
  the image ID. The build is reproducible.
- **Environment.** The operator builds a Lean release and package revisions that the
  verifier release names, in a sandbox. The operator exports the environment, and
  Lean's kernel checks the exported declarations again. Then the operator computes
  `env_root` with envbuild, and compares.

A pinned entry does not expire. Its status is the status that the operator gives it.

`--recheck` verifies one receipt without the signed lists. The verifier reads the
entries of the receipt from `L` without a check of the signature. It uses them only as
build data. It computes the two entries again, pins them, and verifies the receipt with
these two pinned entries only. If the build data is wrong, the image ID or `env_root` is
different, and the verifier refuses. The verifier shows the Lean release, and the
packages with their revisions and repository URLs. The procedure is in
`docs/trust-lists-v2.md`, "Pinning and recheck".

With `--recheck`, the verifier still trusts:

- the verifier release: the guests, Lean releases, packages and policies that it
  names, and its exporter, checker and envbuild;
- the build tools, the sandbox, and Lean's kernel;
- the guest (A4), and the kernels of the kernel policy and their built-in names (A6
  rule 3, K6, A7).

The list key signs the verifier release. Thus, if the list key is stolen, `--recheck`
gives protection only with a verifier release from before the theft, or with a
verifier built from source at a commit that the operator examined.

**How the verifier shows terms.** CE has no names of bound variables. The verifier
shows them as `x0`, `x1`, … It must show each term whole. If a term is too long, the
verifier can write each repeated part one time, with a name. It must show which
variables a part mentions at each place that uses the part.

Two published names can look the same. Thus the verifier shows each published name with
a mark and a number, and different names have different numbers.

**How the verifier shows names.** A verifier reads a name as the declaration that
defines it. This is a declaration of the environment, or the published leaf whose
`names(d)` holds the name.

A name is an environment name if the name tree of the environment has it. The text of
the name does not decide this. A published definition or instance changes what a
statement means, also under a name that looks like a different name.

For each receipt, the verifier must show these things with the leaves:

- the environment: the Lean release, and the packages with their revisions. The entry of
  `J.env_root` gives them. The same name can mean different things in two environments;
- the kernels in `J.kernels`, and the image;
- `owner`, and each entry of `uses`, as key hashes. Without them, P3 and P4 tell the
  reader nothing.

For each published leaf, the verifier must:

1. show its axiom set, and mark each name of the environment as such;
2. list, separately from the statement, each non-environment name that its statement
   reaches through published definitions, values included. The verifier can set some of these
   names apart, because they cannot change what the statement means:
   - a published theorem that a different published declaration mentions. The kernel accepted
     its proof, and all proofs of a statement are equal;
   - a published declaration whose type is `Decidable p` (of the environment), after its
     arguments. All terms of this type are equal;
   - a name that only these declarations mention.

   The verifier must find them from the content of the leaves, and not from their names. It
   must list them, and show them completely when the reader asks;
3. show each subterm that mentions such a name, explicitly;
4. show notation, coercions, implicit arguments and instance arguments in these
   subterms. (`instance : OfNat Nat 2 := ⟨3⟩` makes `2 = 3` read as true.);
5. show `note`, `module` and names as text from the owner, not as claims of Margin;
6. escape control characters and bidirectional characters in this text. (A U+202E in a
   `«»` name changes the order of the text after it.)

## Kernel contract

The guest gives each kernel three parts, in this order:

- the environment openings (E);
- the dependency openings (D);
- the user declarations (U).

The guest guarantees these properties of the three parts:

- **K1 Scope.** Each declaration mentions only names that earlier declarations define,
  or that it defines itself. No name has two definitions. (`envClosed`,
  `openedClosed`, `namesUnique`. For U, the kernels of the clause of A7 check it: K6.)
- **K2 Faithful openings.**
  - Each declaration of E is the committed declaration or its statement form
    (`envOpened`; the bytes that the guest hashed: `envOpening_sound`).
  - Each declaration of D is the committed entry (`openedOnRoot`).
  - The guest gives a statement form to a kernel as an axiom, with its name, universe
    parameters and type. This applies to a statement form of an environment theorem,
    safe definition or safe opaque constant, and of a theorem of a dependency. Thus a
    statement form is never a user declaration (K4).
  - con-ron does not have this mode yet (`docs/kernels.md`). With con-ron, a run opens
    the environment in full and has no dependencies.
- **K3 Built-ins.** Each kernel gives special treatment to some names. For nanoda, these
  are `Nat` and its operations, `Bool.true`/`false`, `String`, `Char`, `List`, `Quot`
  and its operations, and `eagerReduce`. The kernel computes on these names without a
  read of their declarations. If such a name has a definition, an environment
  declaration defines it (`notReserved`, over the built-in names of all kernels of the
  image, and `fresh`). The list of built-in names is part of the `config` hash of the
  kernel.
- **K4 Safe declarations.** E holds only safe declarations (`envOpened`). U holds no
  axioms, statement forms, `Quot`, `unsafe` or `partial` declarations, and no nested
  blocks (`userKinds`; `axiomsOK` and `fresh` also refuse axioms and statement forms).
- **K5 Axioms.** For each declaration in E and D, `ax(d)` is what the environment or the
  dependency committed. For U, the guest computes `ax(d)` (`axiomsOK`).
- **K6 Names.** This is a rule for kernels, not a guarantee of the guest. The protocol
  requires it as a second protection: the proofs of the model do not use its first rule.
  In the model, the checks of the guest give the scope, and A7 alone says that a sound
  kernel refuses a circular proof. One clause of
  the kernel policy contains only kernels that are sound (A7) and that resolve names. A
  kernel that resolves names obeys these rules:
  - Let its context satisfy K1. Then it accepts a module only if these are true:
    - each declaration of the module mentions only names defined before it, or by itself;
    - no name is defined two times in the context and the module together.
  - The names that it adds for `d` are exactly `names(d)`.

## Assumptions

**A1 Receipts.** RISC Zero succinct receipts are perfect:

- A receipt for `(I, J)` exists only if a run of `I` produced `J` (knowledge soundness).
- The receipt shows nothing except `J` (zero knowledge).

**A2 Signatures.** ML-DSA-87 is unforgeable. Only the holder of `sk` can make a
signature that verifies with `pk`.

**A3 Hiding.** Let a person not have the salt `s_i` of a private leaf. Then these things
show nothing about that leaf to that person, except that it exists:

- the interface root;
- the openings of other leaves: their salts, their audit paths and their indexes.

This needs a `salt` with 32 random bytes that is new for each run. It also needs that
`H` with a secret `salt` behaves as a random function (for `s_i` and for the order of
the leaves). The model does not prove A3. A symbolic model can only assume it, as it
assumes A1. Only P7 uses A3. In the model, A3 is a hypothesis of P7
(`KeysHide`): two journals look the same if they are equal after `blind m ks` and nobody
sees the seed `m` or the keys `sealKey m k`, for `k` in `ks`. For Margin, `blind` removes the leaves with
these keys from each root in the journal.

**A4 Guest.** The guest is correct. For the checks, this is proved for the Rust code
(layer 4, see "Model"), if the code around the checks is correct:

- If a run of `I` produces `J`, each check of "Run" is true for its input.
- Each kernel adapter gives its kernel exactly the context and the module.

**A5 Hashes.** Nobody finds a SHA-256 collision among the inputs that the protocol
hashes. Nobody inverts SHA-256.

- Layer 2 of the model assumes a binding commitment to the interface leaves
  (`Commitment`): a root fixes the list of leaves, and a proof that verifies is for a
  leaf of that list.
- Layer 3 makes the commitment a Merkle tree (`merkle`). It proves that the tree is
  binding from the usual symbolic assumption (`HashLaws`): hashes are injective, and
  hashes of different domains have disjoint ranges.
- For the real byte formats, each of these laws is a theorem (`Formats/Hash.lean`). The
  theorem says: if the law fails for two values, then two of the inputs that the
  protocol hashes collide, and the theorem names them. A5 says that nobody finds such a
  collision. Thus, with A5, each law is true for the inputs that the protocol hashes.
  This includes the disjoint ranges of different domains: they are proved, not
  assumed.

**A6 Trust lists.** The trusted entries obey the rules below. The verifier trusts
these parties for this:

- the operator of the verifier: the operator computed each pinned entry again, from
  sources that the verifier release names, or from other sources that the operator
  examined. The operator tested each pair that has a pinned entry;
- the verifier release: its guest recipes, Lean releases, packages, exporter, checker,
  envbuild and default policies;
- if the verifier uses the lists: Margin. Its list key is not compromised. Each list
  that it signed with a `sequence` equal to or more than the minimum of the verifier is
  correct. An older list can be wrong: Margin did not know yet that an entry was bad.
  `recent` refuses it. Thus a verifier must increase its minimum after a revocation. A
  verifier that does not know about the revocation still depends on the older list,
  until its `not_after`.

The trusted entries obey these rules:

1. **Images.** Each image that is not `revoked` is the reproducible build of a
   published guest of its format version, with the kernels that it lists.
2. **Environments.** Each environment that is not `revoked` is a release of Lean (and
   its packages), exported faithfully:
   - its declaration keys are unique;
   - each declaration leaf commits the `names(d)` that Lean added;
   - each declaration leaf commits the exact `ax(d)`. If `ax(d)` is too small, a
     statement can still be true, but the verifier shows a wrong axiom set. If it does not
     show an axiom that is not in `Ax` (for example `sorryAx`), a run can use a
     declaration that is not proved. Thus, before Margin lists an environment, a second
     tool computes each `ax(d)` again (see `trust-lists-v2.md`);
   - its name tree is strictly sorted and lists exactly those names, with the committed
     counts;
   - it is closed: its declarations mention only its names;
   - it defines the names in `Ax`, and the names that kernels expand literals into;
   - each safe declaration with `ax(d) ⊆ Ax` holds. (Declarations that are not safe
     are never opened, and no safe declaration mentions them.)
3. **Built-in names.** Each built-in name of a kernel of a trusted image means what that kernel
   assumes.
4. **Nested blocks.** For each nested block of a trusted environment, each kernel of a
   trusted image of the same format version adds exactly the names that Lean adds. This
   is tested for each pair: at listing, and for each pair with a pinned entry.

Also, the default kernel policy (of the lists, or of the verifier release) satisfies
the clause condition of A7.

**A7 Sound kernels.** Each accepted journal has a sound kernel: one or more clauses of
the kernel policy of the verifier contain only sound kernels (for K6, the same clause). A
sound kernel obeys these rules:

- It refuses a theorem whose type is not a proposition.
- Let its context satisfy K1–K5. (K4 says that the module has no axioms or statement
  forms.)
  Then it accepts a declaration `d` with `ax(d) ⊆ Ax` only if this is true: if the
  context declarations with `ax ⊆ Ax` hold, then `d` holds. Names are read as the
  kernel reads them.
- Statement-only openings: let a kernel prove a result from the statement of a
  declaration. Then the result is true for each value of that
  declaration that satisfies the context, with standard built-in names. In particular, it
  is true for the real value of the declaration. (In the
  model, A7 holds over each completion of what the kernel reads.)

**A8 Local meaning.** Meaning is local. If a declaration holds or not depends only on
the declarations of the names that it reaches.

A1–A4 are the assumptions of layer 1 of the model: cryptography, and a correct guest. A5 and A6
are about hashes and trust lists. A7 is about kernels. A8 is about Lean, and so is the
word "holds" in A6.

## Properties

The model proves each property in layer 1 (see "Model"). Each property has the same
number in the model.

**P1 Soundness.** If `V(L, receipt, leaves)` accepts `J`, these are true:

- The image is a build of Margin's guest, and `J.kernels` has one or more kernels.
- The leaves are exactly the statements that the receipt claims: the final interface.
- Each kernel in `J.kernels` checked each leaf: a finite tree of acceptances by that
  kernel goes down to declarations of the environment. The axiom set of each leaf is a
  subset of `Ax`.

A checked statement is closed: it includes what its names mean, as a reader reads them.
Thus each leaf means to a reader what it meant to the kernels. (In a run, a kernel can
also get environment declarations with axioms that are not in `Ax`. No accepted
declaration mentions them. A7 says that the result of a sound kernel does not depend on
them.)

**P2 Truth.** Under A7 and A8, each leaf holds. Its names are read as the declarations
of the environment, or as other leaves.

**P3 Approval.** If `V` accepts `J`, these are true, for each key that is not
compromised (A2):

- The holder of the key of `J.owner` approved `J`.
- For each `(X, m, Y)` in `J.uses`, the holder of the key of `Y` approved a run whose
  interface root is `X`.
- Nobody can be added to `owner` or `uses` without their approval.

**P4 Attribution.** Each other owner that has a module in the tree is in `uses`. (Not
each module: a module of `Y` that only modules of `Y` build on is not listed.) The owner
of a module is the owner that its journal names. P3 makes sure that the named owners
approved.

**P5 Completeness.** `V` accepts each receipt of a run of the guest that it admits: all
its checks except `allLeaves` are true. It accepts the receipt with all the leaves of
the interface.

**P6 Zero knowledge.** Let two runs of an honest prover have the same view: the same
leaves (with the same `salt`, in a module run) and the same other fields of `J`. Then
the prover sends the same message in the two runs. Thus the attacker cannot see which
run it was. The runs can be different in all other things: the proofs, the private
lemmas, the openings, and the modules of the same owner that they use. A final receipt
and its leaves show only this:

- the public leaves: theorem statements, and definitions in full (the body of a
  definition can contain proof terms; the receipt shows them);
- the axiom set of each leaf;
- `iface_size`, `owner`, `uses` (with the module names of other owners), `kernels`,
  `note`, `env_root`, the image ID and `module`.

The receipt does not show the count of cycles or segments. In RISC Zero 3.1, the claim
of a succinct receipt has no such field, its post-state is fixed, and the seal has a
fixed size.

An owner can open a module to a different owner. Then that owner sees the cone
(statements, and definitions in full). It also sees the salted hashes of the other
declarations. No leaf
commits a proof. Thus no opening confirms a guess about a proof.

**P7 Hiding.** Let two runs have the same view, except for a set of private leaves: their
own leaves, or leaves of the modules that they use. These leaves can be different in all
things, also in their names. If nobody opens these leaves, and nobody steals the `salt`
of their run, nobody sees their salts. The two journals are the same without these
leaves. Thus a person cannot see a
difference between the two runs (A3). P7 says nothing about a leaf that its owner opened
to one person and not to another person. With a stolen `salt`, a person can
confirm guesses about the leaves of the runs with that `salt`, and of no other run. A
stolen owner key does not help with this.

**P8 Composition.** Each receipt of Margin's guest that a person sees comes from a run of
that guest. The signatures that this run used are genuine. The receipts that it got are
valid in the same way, down to the end of a finite tree. A receipt of an image of the
attacker can be false: the guest refuses it (`depsSameImage`). This is why a run can use
receipts of other owners.

## Authorship

The approval in check 9 shows that the owner approved `J`. There is no separate
authorship claim.

The guest checks approvals only where the owner changes. The reason is the cost: each
check costs approximately 13.6 M cycles (spike, 2026-12-14: 11.1 M to decode the public
key, 2.4 M to verify). Thus a build has one check, plus one check for each module of a different
owner. P3 stays true:

- A module that names a different owner gets into `uses` only through a run that
  checked the approval of that owner on it.
- A final receipt names its owner only if the owner approved its `J`. That approval
  covers the own modules of the owner, which `uses` does not list. A person can make a
  module receipt with any `owner`. But that module gets into an accepted journal of
  that owner only through a run that the owner approved.

**Limits.**

- An approval does not expire. An owner key cannot be revoked yet (this needs state).
- An approval of `J_d` works for each person who has `J_d`, its receipt and the
  openings that they need. This is how a module is cited.
- An owner can use a module again in different builds, with different keys. Then the
  module becomes a module of a different owner: it is in `uses` and it links the builds.
  A module run that is used again in different builds also links them (same journal,
  same salted leaves).
- The definitions in a cone go, in full, to each owner that a module is opened for.
  Proofs go to nobody.

## Versions of components

Rule: **each trusted component has an exact ID**. An exact ID is a content hash or a
git commit, never a name or a version that can move. A machine-readable field records
it, at the place where the verifier decides to trust it or not.

| Component | Exact ID | Recorded in |
|---|---|---|
| Guest (Margin's checker code) | Margin release and git commit; the image ID | `L.checkers` entry |
| Kernels | kernel IDs (name, version, source commit, patch hash, configuration hash with built-in names) | journal `kernels`; `L.checkers` entry |
| Allowed axioms `Ax` | fixed by the format version, compiled into the image | `L.checkers` entry (`axioms`, which must be equal to the axioms of the version) |
| Guest dependencies and runtime | `SHA-256` of the `Cargo.lock` of the guest; `risc0-zkvm` version | `L.checkers` entry |
| Guest toolchain | RISC Zero Rust toolchain version; digest of the build Docker image | `L.checkers` entry |
| Proof system | RISC Zero version; recursion control root | `L.checkers` entry; the verifier |
| Format version (`ce1`: CE, domains, `Ax`) | the domain prefix | `L.checkers` and `L.envs` entries (`format_version`); the verifier |
| Environment | `env_root`; Lean version and githash; exporter; Lake packages and the hash of `lake-manifest.json`; `checked_by`; the envbuild commit that computed `ax` | `L.envs` entry |
| Verifier | release, git commit, signed checksums (domain `margin/release/v1`) | release signatures; the verifier prints them |
| Trust lists | the `sequence`, `not_after` and file hashes of the manifest; Margin's list key | the manifest and its signature; the verifier (the public list key, the pinned entries) |
| Formal proofs (Phase 2) | commit of the specification and of the proofs | `L.checkers` entry |

If an image is revoked, each module checked with it must be proved again, because
dependencies must have the same image (`depsSameImage`).

## What a receipt guarantees today

The design permits more than one kernel. Today, the default kernel policy has one kernel. With
this policy, an accepted receipt means:

- **nanoda** (not formally verified) accepted the declarations of the user. con-ron is
  in the image, but its cost is too high for the default (`docs/kernels.md`).
- **Lean's C++ kernel** checked the environment when it was exported (`checked_by`). No
  kernel in the guest checks it again. We trust the conversion of the environment to
  `env_root` by envbuild (with the axiom sets). Its commit records it.
- **Margin's own code** (not yet formally verified) made sure that the kernel contract
  is true, applied the axiom policy and built the interface.

The goal is still two independent kernels (roadmap Phase 1).

## Model

The model is a strand space in Lean, on top of
[StrandsLean](https://github.com/matteobusi/strandslean). It is on branch
`model/strands`, in `model/`.

**What the model proves.** These properties are true in each execution. Each has the
number of "Properties", and is a theorem of layer 1 (`Refinement.<name>`):

- **P1 Soundness** (`soundness`). A verifier accepts a receipt that it received. Then
  the image is good, and the receipt lists one or more kernels. The verifier is shown exactly the statements that the receipt claims, and each kernel
  that the receipt lists checked each of these statements. "Checked" means that a
  finite tree of acceptances by the kernel goes down to the environment.
- **P2 Truth** (`truth`). If one of these kernels is sound, and the environment is
  true, each statement that the verifier is shown is true.
- **P3 Approval** (`approval`). The owner of the receipt approved it for publication.
  Each owner in `uses` approved a module of its own for citing. (This is not true for
  a compromised owner.)
- **P4 Attribution** (`attribution`). The receipt names each owner of a module in its
  tree of runs.
- **P5 Completeness** (`completeness`). A verifier accepts each receipt of a run of a
  good image that it admits, with all the statements that the receipt claims. "Admits"
  means that all checks except `allLeaves` are true. Thus soundness is not true only
  because the verifier accepts nothing.
- **P6 Zero knowledge** (`zero_knowledge`). An honest prover sends the same message for
  all the inputs with the same view (`SameView`). For Margin, the view is what the
  journal is made from: the leaves, `uses`, and the other fields.
- **P7 Hiding** (`hiding`). Let two runs have inputs with the same view, except for parts
  that are sealed with some keys. If nobody opens the keys, and the attacker does not
  steal the seed of the run, the two journals look the same. This is true for each meaning of "look the same" that satisfies A3
  (`KeysHide`). For Margin, the parts are leaves of private interfaces.
- **P8 Composition** (`receipts_valid`). Each receipt that a person sees comes from a
  tree of runs, or from an image that is not good.
- Each lower layer keeps P1–P7 (`restrict`).

All guarantees of the model are in layer 1. Layers 2 and 3 only prove the facts that
layer 1 requires of them, check the design (each check is necessary, the assumptions
can be true), and give steps of proofs.

Layer 1 states these properties for abstract kernels and journals. Each lower layer
keeps them. For Margin (layer 2), under the assumptions, a sound kernel is sound in the
sense of layer 1, and the environment is true. Thus the statements that the verifier is
shown are true.

The attacker controls the network. It has the keys of the compromised principals. It
runs each image, also Margin's guest, on each private input. It makes receipts of its
own images for each journal. It can steal the seed of a run (for Margin, the `salt`).

**What to read.** Lean checks each proof. To know what the model proves, read only
these:

1. `model/MarginModel/Abstract/Protocol.lean`, and the goal at the start of
   `Abstract/Properties.lean`: the contract. They give the participants, the attacker,
   the kernels, what each layer must give (`Refinement`), and the properties.
2. `margin_fills` in `Spec/Refinement.lean`: one statement that tells what the words of
   layer 1 mean for Margin. The definitions that it names are in `Spec/Kernels.lean`:
   the kernels, the base, the claims of a receipt, the view of a run (`SameView`),
   `Sealed` and `blind`.
3. `ShownTrue` and `shown_true` in `Spec/Refinement.lean`, and the definitions that
   they use in `Spec/Meaning.lean`: what "true" means, and the assumptions.
4. The types of `margin`, `Algorithms.implementation` and `MarginCore.core`: each layer is
   a `Refinement`. For `MarginCore.core`, also read what it assumes about the code around
   the checks (`Correct` and `Says`, in `core/lean/MarginCore/Host.lean`).
5. The output of `lake env lean Axioms.lean`: no `sorry`, and only the standard axioms
   of Lean.

Lean does not check two things: that the checks of the model are the checks of this
document, and that the good images run the Rust code of layer 4 (A4). `model/README.md` explains the
other parts of the model.

**Correspondence.** Each check of "Run" is a constructor of `Check`. Each check of
"Verification" is a constructor of `VCheck`. Each has the same name. This table gives
the exceptions:

| Check | In the model |
|---|---|
| `kernelsInImage` | none: `Params.Accepts` gives each kernel ID to each image of the version |
| `envOpened`: the kinds of statement-only openings | not in the model: `Input.stmtOnly` can name any environment declaration. (The model has safety: `Decl.safe`. `envSafe_needed` shows that the safety part of `envOpened` is necessary.) |
| `envClosed` for a statement-only opening | the model checks only the names in its header. The value is closed by A6 (`EnvsClosed`) |
| `axiomsOK` | the model resolves names over the whole module, not only over the earlier declarations and `d`. Thus the model's check is weaker, and the properties are true with it |
| the limit of `2^32` interface leaves | not in the model: a format limit (the leaf index is a `u32`) |
| checks against `env_root` (`envOpened`, `fresh`, `coneEnv`) | the guest cannot know if `env_root` is a correct environment. In the model, these checks tell something only if it is (`Params.GoodEnv`). A receipt with a different root claims nothing (`claims`), and `envListed` refuses it |
| the order of `uses` | a parameter of layer 2 (`Params.arrange`). Layer 4 checks that `uses` is strictly sorted |
| `note` | not in layer 2: the model's `Journal` has no `note`. Thus P3, P6 and P7 in the model say nothing about `note`. It is public: an owner must not write a secret in it. Only the formats put `note` in the approved `journal_hash` |
| the names that a kernel adds (K6, and A6 for nested blocks) | by construction: the guest and the kernels use the same `names` (in the model, this is a part of A7). The model cannot show an attack on this |
| A7: the context satisfies K1–K5 | the model's A7 (`KernelsSound`) has K1, K3 and K4 as hypotheses. It does not have the safety of the context (K4) or the faithful openings (K2). Thus the model asks a little more of a kernel. For Margin, the guest guarantees K2 and K4 (`envOpened`, `openedOnRoot`) |
| A6: a declaration leaf commits the exact `ax(d)` | not in the model: no proof uses it. The model does not say that a shown axiom set is the correct one |
| A7: a sound kernel refuses a theorem whose type is not a proposition | not in the model: the model has no types, and a theorem means its statement |
| A6: the environment defines the names that kernels expand literals into | not in the model: the model has no literals |
| how the verifier shows names; `EnvNames` | normative, but not in the model. The model fixes only how a reader resolves names (`readerMeaning`) |
| `userKinds` | assumed declarations (`isAxiom`: axioms and statement forms) and safety (`Decl.safe`: `unsafe` and `partial`). `axiomsOK` and `fresh` already refuse assumed declarations. `userSafe_needed` shows that the safety part is necessary. `Quot` and nested blocks are not in the model |
| the kernel contract of `kernelsAccept` | `WellScoped` (K1), `BuiltinsStd` (K3), no assumed module declarations (K4), `axiomsOK` (K5), hypotheses of A7 |
| `notReserved` | over one list of built-in names for all images (`Params.builtins`). This is exact for one image, or for images whose kernels have the same built-in names. There is no attack: a tree has one image (`depsSameImage`). Lists for each image in the model would not change the protocol |
| `configOK`, `listsOK` | in `VCheck`. P1 needs `configOK`: without a policy, a receipt with no kernel is accepted (`configOK_needed`). The properties do not need `listsOK`. It makes a revocation mean the same to each verifier that uses the lists. A6 can be true for each configuration with correct pinned entries (`lists_satisfiable`) |
| pinned entries; `--recheck` | `Policy.pinnedImages`, `Policy.pinnedEnvs`, `Policy.useManifest`; A6 assumes the pinned entries correct. How the operator computes them (the build, the build data, the release's recipes and allow-lists, the sandbox) is not in the model. The test of pairs with a pinned entry, and its part of check 11, are not in the model (it has no nested blocks). `honest_accepted_recheck`: the properties are not vacuous without the lists |
| revocation in a list without a signature (6, 11) | in the model. The properties do not need it: it can only cause a refusal |
| statement-only environment openings | `Input.stmtOnly`. Their part of A7 is `Completes`. The model reads each run in full (`fullMeaning`). That the bytes give the kernels `d` or `header(d)` is `Formats.envOpening_sound` |
| the interface, computed by the guest | layer 2: an input that `exportsIn`, `ifaceCone` and `coneClosed` make the cone of the exports. Layer 3: computed (`Algorithms.cone`, sorted by `NameHash.name` if public and by `NameHash.order` if private); the two cone checks are then proved |
| the `not_after` of `recent`; the `axioms` of `formats`; the count and order of `allLeaves` | layer 3 (`Algorithms.verify`). The properties do not need them |
| `receiptOK` | A1: a receipt is a symbolic term that only a run makes |
| the `env_require` of `envListed` | in `VCheck.envListed` and in layer 3. The properties do not use it: A6 makes listed environments correct |
| format versions | the model is one version: `P`, `Good` and `GoodEnv` are of that version. A6 is only about the entries of that version, and `formats` refuses the others |
| `allLeaves` | the commitment to the leaves, in order (`Commitment.commit`; layer 3: the root of the RFC 9162 tree, `Tree.ofList`). Count and order make the RFC 9162 root determine the leaves, unless two inputs of the two trees collide (`Formats.root_inj`) |
| absence proofs | their result, `envDecl e n = none` (A6 makes `envDecl` a function) |
| `axiomsOK` refuses a name that resolves to nothing | layers 2 and 3 (`Check.axiomsOK`) |
| identifiers of different kinds | different types: `Principal`, `Image`, `Kernel` (also the other checkers of `checked_by` and `env_require`), `Module`, `Hash`. Thus the model cannot use one kind for a different kind. The bytes also keep them apart: an owner is a hash with its own domain, at fixed places; the zkVM computes image IDs, and receipts bind them (A1); kernel and module IDs are at fixed places of encodings that read back in one way. All hashes have one type. An `env_root` and an interface root are both free bytes in the input. Only the domains (A5) keep them apart, so the model lets the attacker use one for the other |
| signatures of the list key on releases | not in the model. Their domain keeps them apart from the signatures on trust lists |

In the model, hashes are numbers. Layer 2 commits the interface leaves with a binding
commitment (A5, `Commitment`). Layer 3 makes it a Merkle tree with the shape of RFC 9162
(`merkle`), whose hashes are injective, with disjoint ranges (`HashLaws`). Names are a
part of the syntax (`Syntax.Name`). Layer 2 uses only their equality. Layer 3 sorts
leaves by hashes of the name (`nh`, a parameter of layer 3; `NameHash`). Layers 1 and 2 name no
hash function, signature scheme, encoding, version string or data structure. Thus the model
checks the logic of the protocol.

`Formats/` checks the bytes:

- each encoding reads back in one way only;
- each hash law of the model is true unless two named inputs collide;
- audit paths and absence proofs are sound (`Formats/Paths.lean`);
- a statement form holds no proof (`DeclForm.header_proof_free`);
- an environment opening gives the kernels `d` or `header(d)` (`envOpening_sound`).

`Link/` relates parts of the two (see "Layers" below).

**Results.**

- `margin` (layer 2) and `Algorithms.implementation` (layer 3): under A6, each is a
  refinement of layer 1. Thus P1–P8 are true for Margin. Each proves the facts that
  layer 1 requires, with a lemma `margin_<fact>`: for example, `margin_claims_checked`
  uses an invariant of the guest, `GoodTree` (`guest_preserves`).
- `kernels_sound`, `envBase_true`: under A6, A7 and A8, a sound kernel is sound in the
  sense of layer 1, and the environment is true. Thus `shown_true`: the statements that
  a verifier is shown are true (`ShownTrue`).
- The model does not use the first rule of K6 (a kernel refuses a module that is not
  well scoped). The checks of the guest are sufficient: `namesUnique`, and the part of
  `axiomsOK` that refuses a name that resolves to nothing.
- Steps of the proofs (`Steps`, `Spec/Steps.lean`): `verifier_sound` gives P1, P3 and
  P4 in the terms of layer 2 (`Accepted`), under A6 only. `published_attributed`: an
  owner in the tree declared each published leaf. `entries_proof_free`: no entry holds
  a proof.
- Checks of the design (`Design`): `lists_satisfiable`: A6 can be true for each
  verifier configuration whose pinned entries are correct. `verifier_sound_needed_only`
  and `shown_true_needed`: the same results, for an image and a verifier that do only
  the necessary checks. For each necessary check, `Sanity/` has an attack without that
  check. The exception is `policy`: the conclusion of `verifier_sound` restates it
  (`Accepted.policy`). `fresh` for each name and `openedClosed` for each source each
  have an attack on the narrower check.
- `Sanity/` shows that the hypotheses can be true: `honest_accepted`,
  `honest_admitted`, `honest_zk`, `honest_sealed`, `honest_blind`.
  `stolen_seed` shows why P7 needs a `salt` that is not stolen. All the assumptions can
  be true together (`toy_assumptions`).
- There is no `sorry`. The proofs use only the standard axioms of Lean.

`model/README.md` tells what each check is for, what is not in the model, and what the
model and the independent reviews found.

**Layers.** The model has four layers. Each layer is a folder:

- Layer 1: the contract (`Abstract/`). It states the goal. Some parts are parameters:
  what journals are, the good images (`Good`), what receipts claim (`claims`) and what
  the verifier accepts (`Accepts`). A layer gives the parameters and proves seven facts
  about them. Layer 1 proves the goal from these facts. A layer cannot change the goal. Each image that is not good is an image of the attacker
  (`Pen.forge`). Thus a layer cannot make the attacker weaker.
- Layer 2: Margin's protocol (`Spec/`). `margin` gives the parameters. `ShownTrue` tells
  what P2 gives for Margin. Its proof uses an invariant of the guest (`GoodTree`). The invariant is not part of the
  contract.
- Layer 3: the concrete protocol (`Concrete/`). It has the roles as algorithms that
  run (`Algorithms/`), the bytes (`Formats/`), and lemmas between them (`Link/`).
- Layer 4: the Rust code of the checks (`margin-core`, in `core/`), translated to Lean by
  Aeneas, with its real bytes and hash inputs. It is a refinement of layer 2
  (`MarginCore.real`).

The algorithms are a refinement of `margin` (`Algorithms.implementation`). Layer 2's
guest can commit each journal that `run` commits. Layer 2's verifier accepts each
journal that `verify` accepts. Thus the goal is true for the algorithms, with the same
`ShownTrue` (`Algorithms.system_true`), and `Accepted` (`Algorithms.system_sound`).
`run` commits an honest input (`Algorithms.run_complete`). The attacker exists only in
layer 1.

`Link/` has component lemmas. They are a part of a proof that layer 2 follows from the
formats:

- the root of the bytes is the root of the algorithms' Merkle tree (`Tree.ofList`),
  with SHA-256 (`Link.root_ofList_link`);
- a declaration read from CE has `entry(d)`, `header(d)`, `names(d)` and only `refs(d)`;
- an environment opening or an absence proof that verifies gives what layer 2's
  `envOpened` and `fresh` require (`Link.envOpening_link`, `Link.envDecl_link`,
  `Link.fresh_link`).

These parts are not composed yet:

- layer 2's `envDecl`, read from a listed environment;
- `env_root` with the two tree roots;
- a guest at the level of bytes;
- dependency openings, leaf salts, the journal and the inputs of the verifier;
- the order of leaves: layer 3 sorts by its parameter `nh`, but `nh` is not linked to
  the name hash and to `leafOrder` of the bytes;
- layer 2's leaves and `Formats.leafHash`: `Link.root_ofList_link` takes any leaf hash.
  Thus what `allLeaves` needs is not composed;
- the sizes of the hashed input sets: a tree with more than `2^256` leaves has a
  collision. Thus `root_inj` has meaning only for real tree sizes.

Layer 4 is not a refinement of layer 3, because the two do different work. The guest of
layer 3 computes the journal and the interface. The Rust code checks a journal and an
interface that the prover proposes. Thus the Rust code is smaller.

`margin-core` gets only these things from outside (the trait `Outside`): SHA-256, the
answers of the kernels, the verified receipts and the verified signatures. The proof assumes:

- SHA-256 has no collision among the inputs of the execution (A5);
- receipts and signatures are not invented (`OutsideSays`, for A1 and A2);
- a good image commits a journal only if the check passes (A4).

`core/README.md` gives all the assumptions. The code outside is in `shell/`: the zkVM program,
the adapter of nanoda, the signatures, the trust lists and the verifier. It is not proved.
`shell/README.md` tells which lines to read. The guest in `shell/` also refuses `kernels` and
`ax(d)` that are not strictly sorted. The layers of the model use them as sets.

These parts are not written yet: con-ron as a second kernel, the build of the lists and
`--recheck`, and a CE that shares equal parts of a term.

## Decisions

| Decision | Reason |
|---|---|
| One kind of journal. A final receipt is a module with a public interface | one set of rules; ready for public reuse later |
| `owner` is always a key hash. An anonymous owner uses a new key for each build | no special case; a key for each module would show the count of modules |
| `uses` lists "X by Y" only for modules of other owners | this is a citation, not co-authorship; the count of the owner's own modules stays private |
| One axiom rule: `ax(d) ⊆ Ax` for each user declaration. User declarations are never axioms (`userKinds`, K4) | the forbidden constants are axioms that are not in `Ax`; one rule for libraries and results; nanoda permits all axioms |
| No `unsafe` environment openings. No nested blocks in modules (`ce1`) | A6 can vouch only for checked declarations; the names of nested blocks depend on the analysis of the kernel |
| A format version (`ce1`) fixes `Ax`, CE and each format, in each domain. The lists name the version of each entry | an image that reads bytes differently, or that allows other axioms, cannot be combined with roots and journals of a different version |
| Each name that a user declaration defines is proved absent from the environment, in each run | no user name hides an environment name; environment names in dependency leaves need no tags; built-in names stay the names of the environment |
| The environment root has a name tree, and commits the sizes of both trees | absence proofs must cover constructors and recursors; the guest checks audit paths against committed sizes |
| An inductive block is one declaration with more than one name | the constructors fix the meaning of a type: they must come from the same place |
| The kernel ID holds the built-in names of each kernel. The image refuses the built-in names of all its kernels in user declarations | kernels compute on them without a read of their declarations; each run of a tree refuses the same names |
| The guest closes environment openings and dependency openings (K1) | kernels trust the context that they get |
| Closure for each dependency that a declaration is opened from | names are unique only in a run; diamonds must agree |
| Cones follow statements and definition values, never proofs. Theorems are opened as statements only | modular checks (each run checks its own proofs); proofs stay private; con-ron needs a mode for a statement-only context (`docs/kernels.md`) |
| A cite approval names no citer | the openings decide who can cite; one signature for each module |
| The guest computes the interface: exactly the cone of the module's own exports | the prover has no freedom. This is not consent: a cite approval lets the citer publish each entry that it got |
| Statement-only environment openings carry the header bytes. The guest hashes them and gives them to the kernels | the kernels get exactly what the leaf commits |
| Lean defines the formats (`Formats/`). The text describes them | encodings are proved to read back in one way only; A5 becomes "no collision among named inputs"; `margin-core` refines this target |
| The bytes of CE are left to `margin-core`. The protocol fixes only the requirements for CE | the bytes depend on the exporter and the kernel interface; it is better that the refinement target agrees with the types of the implementation |
| Each hash and each signed message starts with its domain as a `str` (no bare tag bytes, thus no RFC 9162 `0x00`/`0x01`) | one rule for domain separation, proved one time; from RFC 9162, Margin keeps only the tree shape |
| Public leaves are sorted by name hash. The verifier computes the root again from all public leaves | one check gives the positions and the different names |
| Private leaves are sorted by a hash of the salt and the name hash. The guest computes the order | the index of a leaf shows nothing about its name or about the order of the run; the owner cannot choose a bad order by accident |
| Leaves commit `entry(d)` (with its kind), not `decl_hash(d)`. Openings are entries. Leaves have no origin field | no leaf commits a proof; the kind is bound; an origin could not be computed or checked |
| Each private leaf has its own salt | unopened leaves on audit paths confirm no guesses |
| The run must open something from each dependency (`depsUsed`) | a citer needs the owner's openings, not only its receipt and approval |
| The guest checks the owner's approval where the owner changes | nobody is named without consent; one signature for each build, not one for each run |
| Dependencies have the same image and the same `env_root` | simple; examine again for environment receipts |
| Two approval domains, `publish` and `cite` | the purpose is part of what the owner signs, not only a field of the journal; an approval for one purpose is never valid for the other |
| Kernel IDs with version, source commit, patch hash and configuration hash | to trust or distrust exact kernel versions over time |
| `kernels` in the journal, as an intersection over the tree. The kernel policy of the verifier decides | to distrust a kernel needs no revocation |
| The trust lists are signed as one manifest | an old environment list cannot be combined with a new checker list |
| One list key (Margin's), and pinned entries instead of `k` of `n` signers | the image ID and `env_root` of each entry can be computed again. A verifier that does not trust the list key, or thinks that it is stolen, computes the entries (`--recheck`), and needs no other signers. It still trusts the code of Margin (A4) and its verifier release, but not the key |
| Verifiers list non-environment names, and never hide a subterm that mentions one | published definitions and instances change what a statement means, also through notation |
| Symbolic model on StrandsLean. Receipts are `zk i j`, without the witness as a subterm | one framework now, and for the parts with state later |

## Possible extensions

These extensions have no design. Add them only if real developments need them.

- **Theorems exported with their proof.** This is for proofs that unfold a theorem of a
  different module of the same owner. The owner marks the export. Its leaf has a flag.
  The guest opens it in full only in runs with the same `owner`. Other owners get its
  statement. `owner` is not authenticated in a module run: a person can make a module
  run with any `owner`. Thus the guest would need the approval of the owner first. The
  declarations that the proof mentions go into the cone under the rules of "Interface".
- **Cite approvals that name the citer**: `cite(J_d, owner')`. Then a person who gives
  openings to others would leak their content, but not the right to cite. This needs
  one signature for each citer, not one for each module.

## Open questions

- **Environment receipts.** con-ron needs each environment declaration in full, and
  checks it again in each run. This costs too much for large environments
  (`docs/kernels.md`). An environment could be checked one time, in a receipt that runs
  can use again. This needs its own design. The receipt would also replace the trust in
  the conversion by envbuild.
- **Public reuse** of final receipts as dependencies.
- **State**: expiry of approvals, revocation of owner keys, and the memory of the
  verifier for list sequences.
