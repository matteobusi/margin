# Trust lists, format 2 (draft)

Status: draft. `shell/lists` makes these lists and `shell/verifier` reads them. No list signed by the
release key exists yet: the verifier uses the entries of the release (`shell/verifier/release/`).

## Role

A receipt proves only that the program with image ID `X` produced journal `J`. Two lists
say what that means (`L` in `docs/protocol.md`, assumption A6):

- `checkers.json`: which image IDs are reproducible builds of the Margin guest, and which
  kernels each one contains. Without it, any program could print "theorem T, checked".
- `envs.json`: which environment roots are real Lean or Mathlib releases. The guest
  trusts every declaration under `env_root` without checking it, so a fake root could
  contain any axiom.

Neither list depends on a user's development. `checkers.json` changes with Margin
releases; `envs.json` with the Lean and Mathlib versions supported (proposal: every
tagged Mathlib release, plus commits on request). Margin signs them with one list key.
A verifier that does not trust that key computes the image IDs and environment roots it
needs again and pins them ("Pinning and recheck"), so there are no other signers (`docs/protocol.md`, "Decisions").

## Rule

**Nothing is trusted unless it is named exactly.** Every trusted component has a content
hash or a commit in a structured field (`docs/protocol.md`, "Versions of components"). Policies are
allow-lists of exact IDs.

## JSON profile

Every list file and the manifest are I-JSON (RFC 7493), read strictly, so that two
verifiers never read one signed file differently:

- UTF-8, no byte-order mark; a duplicate member name refuses the file;
- a member the verifier does not know refuses the file (as do unknown statuses and
  formats, "Statuses");
- these two rules do not apply inside build data (such as `margin`, `toolchain`,
  `verification`, `exporter`, `envbuild`): `margin-verify` does not read it. A tool that
  does, such as `--recheck`, must read it strictly;
- digests, image IDs, keys and commits are lowercase hex of their exact length (32-byte
  digests: 64 characters; git commits: 40);
- numbers are integers in `[0, 2^53)`;
- `not_after` and `since` are RFC 3339 UTC instants with `Z` and no fractional seconds
  (`2027-03-14T00:00:00Z`); a list is valid while the current time is strictly before
  `not_after`;
- names (`Ax`, built-in names) are Lean names in their text form, compared as strings:
  components separated by `.`, a string component wrapped in `«»` unless it is an
  identifier atom, a numeric component in decimal (Lean 4's `Name.toString` with
  escaping); lists of names are sorted by UTF-8 bytes, strictly;
- kernel IDs are written `name@version/source/patches/config` (`docs/protocol.md`,
  "Journal"), and compared as their fields.

## The manifest

The two lists are signed together, as one manifest, so that a verifier never combines a
current list of one kind with an old one of the other (for example a current
`checkers.json` with an `envs.json` from before a revocation):

```jsonc
{
  "format": 2,
  "sequence": 18,
  "not_after": "2027-03-14T00:00:00Z",
  "checkers": "<SHA-256 of checkers.json>",
  "envs": "<SHA-256 of envs.json>"
}
```

Margin's list key signs `str("margin/lists/v2") ‖ SHA-256(manifest bytes)` (`str` as in
`docs/protocol.md`, "Formats") with ML-DSA-87 (FIPS 204, pure, empty context). The domain
has no format version: the lists hold entries of several. The list files carry no
sequence, expiry or signature of their own. The signature is in `manifest.sig.json`,
in the same JSON profile:

```jsonc
{ "format": 2, "pk": "<2592 bytes, hex>", "sig": "<4627 bytes, hex>" }
```

A verifier is configured with Margin's list public key (`list-key.json`:
`{ "format": 2, "pk": "<pk, hex>" }`; a release compiles in a default). It accepts the
manifest if `pk` is that key and `sig` verifies. The list key is the release key. A key change is a new `list-key.json`,
shipped with a release.

## `checkers.json`

```jsonc
{
  "format": 2,
  "default_policy": {
    "require": [
      ["nanoda@<version>/<source>/<patches>/<config>"]
    ],
    "env_require": [
      ["lean4@<githash>"]
    ]
  },
  "checkers": [{
    "image_id": "…",
    "format_version": "ce1",
    "status": "accepted",
    "status_reason": "…",
    "since": "2026-12-14T00:00:00Z",
    "margin": { "release": "0.1.0", "commit": "…" },
    "kernels": [
      { "name": "nanoda",  "version": "0.4.33", "source": "…", "patches": "…", "config": "…" },
      { "name": "con-ron", "version": "0.1.0",  "source": "…", "patches": "0…0", "config": "…" }
    ],
    "axioms": { "allowed": ["Classical.choice", "Quot.sound", "propext"] },
    "guest_lock": "SHA-256 of the guest's Cargo.lock",
    "risc0": { "version": "3.1.0", "control_root": "…" },
    "toolchain": { "rust": "1.97.0", "docker": "sha256:…" },
    "verification": null,
    "rebuild": "…"
  }]
}
```

- `kernels`: the kernel IDs compiled into the image; a journal's `kernels` must be a
  subset.
- `format_version`: the format version the image implements (`ce1`: CE, the domains and
  `Ax`). A verifier accepts only entries of the versions it implements, and an image only
  with an environment of the same version.
- `axioms`: the allowed axioms `Ax` compiled into the guest, shown so that verifiers see
  what they accept, sorted by UTF-8 bytes; it must equal the version's `Ax`, exactly, or
  the verifier refuses the entry.
  Every user declaration must have `ax(d) ⊆ Ax`; `sorryAx` and the compiler axioms are
  simply not in `Ax`.
- A kernel's `patches` and `config` hashes are computed as in `docs/protocol.md`
  ("Journal"); `config` covers its configuration and its list of built-in names (K3).
- `verification`: `{ "spec": "<commit of spec/lean>", "proofs": "<commit of the guest
  proofs>" }` once Margin's own correctness proofs exist (roadmap Phase 2); `null` before.
  It concerns Margin's code, never a user's development.

## `envs.json`

```jsonc
{
  "format": 2,
  "envs": [{
    "env_root": "…",
    "format_version": "ce1",
    "status": "accepted",
    "lean": { "version": "4.36.0", "githash": "…" },
    "exporter": { "name": "lean4export", "version": "3.1.0", "commit": "…" },
    "envbuild": { "commit": "…" },
    "packages": [],
    "lake_manifest": null,
    "checked_by": ["lean4@<githash>"],
    "rebuild": "…"
  }]
}
```

- `envbuild.commit`: the Margin code that computed the axiom sets, which `env_root`
  commits to.
- `packages`: every Lake package of the environment, `{ "name", "url", "rev" }` with `rev` a
  commit (Mathlib, Batteries, Aesop, …); empty for Lean core alone. The first is the one whose
  module is the environment. `lake_manifest`: the `SHA-256` of its `lake-manifest.json`, which
  gives the others; `null` when `packages` is empty.
- `rebuild`: the command that made the environment. If it has `--cache yes`, the build of the
  packages came from Mathlib's servers. Then Lean checked every proof again, but nobody checked
  that the definitions are those of the sources. A build without it checks that: its root must be
  the same.
- `checked_by`: the exact IDs of the kernels that checked every declaration of the
  environment: Lean's C++ kernel (`lean4@<githash>`), which checks every declaration
  of the export again, in a new process, from the exported bytes that envbuild hashes
  (not from the build: a package can skip the kernel at build time, with
  `debug.skipKernelTC` or by writing `.olean` files), and, where run,
  other kernels on the full export, off-chain (for example nanoda natively). The
  verifier's `env_require` policy applies to it, with the same clause rules as
  `require`.
- **Axiom sets (A6).** Before listing an environment, Margin computes `ax(d)` again for
  every declaration of the export, with a second tool that shares no code with envbuild
  (for example Lean's own `collectAxioms`, on the environment that the kernel check
  rebuilds from the export; for a block, the union over `names(d)`). Every set must equal
  the one its declaration leaf commits. If one differs, the environment is not listed.
  Pinning and `--recheck` do not need the second tool: they rely on the accepted envbuild.
  In the code: envbuild is `margin-lists` (`shell/lists`), and the second tool is its
  `Check.lean`, which also compares `names(d)`.
- **Nested blocks (A6).** Before signing a list, Margin checks, for every pair of a
  listed image and a listed environment of the same format version, that each kernel of
  the image adds, for every nested inductive block of the environment, exactly the
  `names(d)` its declaration leaf commits. Listing a new image re-checks it against
  every listed environment; listing a new environment, against every listed image. A
  pair that fails is not listed together: the image or the environment is withheld.

## Statuses

| Status | Receipts |
|---|---|
| `accepted` | accepted |
| `superseded` | accepted: a newer entry exists, nothing is wrong with this one |
| `revoked` | refused (`status_reason` says why, for example a soundness bug) |

A status, format or field the verifier does not know makes it refuse the list. An entry
appears at most once (by `image_id`, by `env_root`): a list with a repeated entry is
refused.

## `sequence` and expiry

`sequence` and `not_after` are the manifest's. Each signed manifest, a re-signing with
no change included, increases `sequence`.

**New list formats.** The list format is the manifest's domain (`margin/lists/v2`). A
new format, even one that only adds a field, is a new domain, published next to the old
one for as long as deployed verifiers read it, each with its own `sequence`; a verifier
reads only the newest format it implements, and never falls back to an older one it is
given. A release's `min_sequence` is per format it implements. (An unknown field refuses
a list, so adding one in place would stop every deployed verifier.)

Three rules stop an attacker from serving an
older signed list from before a revocation:

- **Expiry.** Every list has `not_after`, a date covered by the signature. The verifier
  refuses a list after that date. Lists are valid for 90 days; Margin re-signs them
  before they expire, even when nothing changed.
- **Release floor.** Every Margin release has a `min_sequence`, compiled in.
  The verifier refuses lists below it.
- **Memory.** A verifier that keeps state refuses a list with a lower `sequence` than the
  highest it has seen.

Lists built into a binary follow the same rules: they expire too.
`--allow-expired-lists` uses an expired list explicitly; the result is not an
acceptance (`docs/protocol.md`, "Verification": every check must hold) and says so. The
first two rules need only a clock; the third needs state, so it is outside the stateless
protocol model.

## Kernel policy

`require` is a list of clauses; each clause is a list of exact kernel IDs
(`name@version/source/patches/config`). `env_require` has the same clause rules over
checker IDs: kernel IDs, or `lean4@<githash>` for Lean's own kernel on the export; it applies
to the `checked_by` of the environment entry. A checker ID is a kernel ID or
`lean4@` followed by a 40-character commit; no kernel is named `lean4`. A journal satisfies the policy if, for every clause, at least
one kernel in `J.kernels` is in the clause.

| Policy | `require` |
|---|---|
| nanoda only (default today) | `[["nanoda@A"]]` |
| nanoda and con-ron | `[["nanoda@A"], ["con-ron@B"]]` |
| con-ron, either of two versions | `[["con-ron@B", "con-ron@C"]]` |

(`A`, `B`, `C` stand for `version/source/patches/config`.)

- Trust a new version: add its exact ID to a clause.
- Distrust a version: remove it. Receipts that another listed kernel also checked stay
  valid if that kernel satisfies the clause.
- There are no wildcards and no deny-list: a kernel version is accepted only once it is
  named.
- The default policy is part of the signed list, and Margin vouches for it (A6).
  Without the signed list, the release's compiled-in default applies (A6 too).
  A verifier's own policy (command line) replaces it, with the same format.
- A policy with no clause, or with an empty clause, is refused.

## Pinning and recheck

A **pinned entry** is a full entry of `checkers.json` or `envs.json` in the verifier's
configuration (`pinned.json`: `{ "format": 2, "checkers": [...], "envs": [...],
"pairs": [[image_id, env_root], ...] }`, same fields). The verifier trusts it without a
signature, together with the entries of the signed lists, if it uses them. A pinned
entry replaces the listed entry with the same `image_id` or `env_root` as a whole; a
`revoked` in either one refuses (`docs/protocol.md`, "Verification", checks 6 and 11).
A receipt whose image entry or environment entry is pinned is accepted only if `pairs`
has its pair: the operator ran the nested-block test ("`envs.json`") on it (check 11).

**What a release names.** Each verifier release compiles in, for each format version it
implements:

- the guest recipes: `{ "margin": {release, commit}, "toolchain", "guest_lock",
  "risc0": {version, control_root} }`, one for each accepted guest (earlier ones
  included);
- the exporter, checker (the program that runs Lean's kernel on an export) and
  envbuild commits, for each accepted Lean release;
- the default `require` and `env_require`. `env_require` names the accepted Lean
  releases (`lean4@<githash>`); it can differ from the signed `default_policy`, which
  applies when the verifier uses the lists, and refuses nothing by itself;
- the accepted package revisions: `{ "name", "url", "rev" }` (for Mathlib, its release
  tags).

An operator can add other sources to its configuration, after it examined them; it is
then responsible for them (A6).

**Pinning.** An operator pins only an entry that it computed again:

- **Image.** Build a guest recipe, and compare the image ID. `kernels` and `axioms`
  come from the same build; `risc0` comes from the recipe.
- **Environment.** The root is a Lake project with no code of its own: a lakefile that
  requires exactly the `packages`, at their accepted `url` and `rev`, and the
  `lake-manifest.json` that this resolves to (its hash is `lake_manifest`). Every
  package in that manifest, transitive ones included, must be an accepted package
  revision. Fetching, Lake resolution (which runs package lakefiles) and the build run
  in a sandbox (network only for fetching from the accepted URLs; only the build
  directory writable), with Lean at an accepted `lean.githash`. Then, outside the
  sandbox and with tools from outside the build directory that run no package code:
  export every module of Lean core and of the packages with the accepted exporter; check every exported declaration again with
  Lean's kernel, in a new process, from the export; run the accepted envbuild on the
  export; compare `env_root`. `checked_by` lists only the checkers the operator ran (at
  least `lean4@<githash>`).
- **Pairs.** Run the nested-block test for each pair with a pinned entry to be
  accepted, and add it to `pairs`. A pinned image has no pair with an environment that
  the lists add later: the verifier refuses that pair until the operator tests it.

**Recheck.** `margin verify --recheck` verifies a receipt without the signed lists:

1. It reads the entries of the receipt's image and environment from lists of any source
   (by default the lists built into the binary), without checking their signature, as
   build data only: the format version, `lean.githash`, `packages`, `lake_manifest`.
2. It builds the release's guest recipes for that format version until one gives the
   receipt's image ID. It never uses the entry's `margin`, `toolchain`, `guest_lock` or
   `risc0`.
3. It computes the environment as in "Pinning", with accepted sources only. It never
   uses the entry's `exporter` or `envbuild`.
4. It runs the nested-block test for the pair, and pins both entries, with
   `checked_by = ["lean4@<githash>"]`.
5. It verifies with these two pinned entries alone (not the pins saved before), and with
   the policies of the command line or the release defaults. Its `env_require` also
   decides the accepted Lean releases. A pinned environment has only
   `lean4@<githash>` in `checked_by`, so a policy that needs another checker refuses
   under recheck.

Wrong build data gives a different ID, and the verifier refuses. A `revoked` in the
unsigned lists still refuses, but it protects only if the lists are genuine: by default,
only the revocations known when the binary was built. `--save-pins` keeps the pins and
the pair in `pinned.json`.

A pinned entry does not expire, and its `status` is what the operator sets: to follow
revocations, the operator reads the signed lists (a revocation there refuses even a
pinned entry, if the verifier uses them), or removes the entry.

In the code, recheck is two commands, `margin-lists pin` and then `margin-verify --pinned`
(`shell/README.md`, "Without the signed lists"), for now for Lean's own modules only. It is simpler than
the steps above: it reads no list, since the operator names the Lean program and the module; and the
one recipe of a guest is the commit that is checked out.

What recheck still trusts, and the stolen-key caveat, are in `docs/protocol.md`
("Verification"). Phase 2 proofs (`verification`) reduce the trust in the release.

## Implicit trust and fixes

| Implicit trust | Fix |
|---|---|
| The lists built into the binary are used when no list is given | Keep, but every result prints the lists used: their `sequence` and `SHA-256`; they expire like any list (`not_after`) |
| The environment's own check (Lean's C++ kernel) was implicit | `checked_by` in each environment entry, and the `env_require` policy |
| An old signed list could be replayed after a revocation | `not_after` (90 days), the release's `min_sequence`, and the verifier's memory |
| A current list of one kind could be combined with an old list of the other | one signed manifest covers both files |
| The same key could sign lists and approvals | distinct signing domains (`margin/lists/v2`, `ce1/publish/v1`, `ce1/cite/v1`); list keys are not owner keys |
| An external list without signatures is used as given | **Refused by default.** An external list needs a signature of the configured list key; `--unsigned-lists` uses it explicitly; the result is not an acceptance, and says so. To trust nobody's signature, recompute and pin (`--recheck`) |
| One list key: whoever has it can list any image or environment, and sign a release | The key is kept offline. A verifier that does not trust it uses `--recheck`, or pins entries it computed, with a release from before any theft or built from source at a commit the operator examined |
| Rebuilding an environment runs the packages' build code | The build runs in a sandbox; the export is checked again by Lean's kernel in a new process |
| RISC Zero's verifier checks the recursion control root that its library version ships with | The verifier checks the receipt's control root against the image entry's `risc0.control_root` |
| The browser verifier runs WebAssembly, JavaScript and lists served by the website | Documented (`docs/security.md`). For now the website has no lists: it accepts the entries of the release, compiled into the verifier |
| `prove.sh` checks the `margin` binary against checksums in the script, from the website; it checks the ML-DSA signature only if OpenSSL supports it | Documented; affects the prover's machine, not soundness |
| The axiom policy is fixed in the guest | Shown in the entry (`axioms`) |
| Unknown statuses, formats or fields | Refused |
| The default `list-key.json` (the release key) comes from the website | Trust on first use, documented; publish the key in more places |
| The release key signed raw `SHA256SUMS` bytes, without a domain (legacy) | The list key signs only messages that start with a domain; release checksums are signed as `str("margin/release/v1") ‖ SHA-256(SHA256SUMS)`; the legacy `prove.sh`, which checks the raw-bytes signature, must change with it |
