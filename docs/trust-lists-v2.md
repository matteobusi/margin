# Trust lists, format 2 (draft for DESIGN.md v2)

Status: draft, 2026-12-14. Replaces the format in `spec/trust-lists.md` once implemented.

## Role

A receipt proves only that the program with image ID `X` produced journal `J`. Two lists
say what that means (`L` in `docs/protocol.md`, assumption A4):

- `checkers.json`: which image IDs are reproducible builds of the Margin guest, and which
  kernels each one contains. Without it, any program could print "theorem T, checked".
- `envs.json`: which environment roots are real Lean or Mathlib releases. The guest
  trusts every declaration under `env_root` without checking it, so a fake root could
  contain any axiom.

Neither list depends on a user's development. `checkers.json` changes with Margin
releases; `envs.json` with the Lean and Mathlib versions supported (proposal: every
tagged Mathlib release, plus commits on request). The maintainer signs them today
(`n = 1`); independent rebuilders join later (k of n, as in format 1).

## Rule

**Nothing is trusted unless it is named exactly.** Every trusted component has a content
hash or a commit in a structured field (`docs/protocol.md`, "Versioning"). Policies are
allow-lists of exact IDs.

## `checkers.json`

```jsonc
{
  "format": 2,
  "sequence": 18,
  "default_policy": {
    "require": [
      ["nanoda@<source commit>+<patch hash>"]
    ]
  },
  "checkers": [{
    "image_id": "…",
    "status": "accepted",
    "status_reason": "…",
    "since": "2026-12-14",
    "margin": { "release": "0.1.0", "commit": "…" },
    "kernels": [
      { "name": "nanoda",  "version": "0.4.33", "source": "…", "patches": "…" },
      { "name": "con-ron", "version": "0.1.0",  "source": "…", "patches": "0…0" }
    ],
    "axioms": { "allowed": ["Classical.choice", "Quot.sound", "propext"],
                "forbidden": ["Lean.ofReduceBool", "Lean.trustCompiler", "sorryAx"] },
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
- `axioms`: the axiom policy compiled into the guest, shown so that verifiers see what
  they accept.
- `verification`: `{ "spec": "<commit of spec/lean>", "proofs": "<commit of the guest
  proofs>" }` once Margin's own correctness proofs exist (roadmap Phase 2); `null` before.
  It concerns Margin's code, never a user's development.

## `envs.json`

```jsonc
{
  "format": 2,
  "sequence": 9,
  "envs": [{
    "env_root": "…",
    "root_format": 3,
    "status": "accepted",
    "lean": { "version": "4.36.0", "githash": "…" },
    "exporter": { "name": "leanexport", "version": "3.1.0" },
    "envbuild": { "commit": "…" },
    "mathlib": null,
    "rebuild": "…"
  }]
}
```

`envbuild.commit`: the Margin code that computed the axiom sets, which `env_root`
commits to.

## Statuses

| Status | Receipts |
|---|---|
| `accepted` | accepted |
| `superseded` | accepted: a newer entry exists, nothing is wrong with this one |
| `revoked` | refused (`status_reason` says why, for example a soundness bug) |

A status, format or field the verifier does not know makes it refuse the list.

## `sequence`

Each published change increases `sequence`. A verifier that keeps state refuses a list
with a lower `sequence` than the highest it has seen: this stops an attacker from serving
an older signed list from before a revocation. This needs state, so it is outside the
stateless protocol model.

## Kernel policy

`require` is a list of clauses; each clause is a list of exact kernel IDs
(`name@source+patches`). A journal satisfies the policy if, for every clause, at least
one kernel in `J.kernels` is in the clause.

| Policy | `require` |
|---|---|
| nanoda only (default today) | `[["nanoda@A+P"]]` |
| nanoda and con-ron | `[["nanoda@A+P"], ["con-ron@B+0"]]` |
| con-ron, either of two versions | `[["con-ron@B+0", "con-ron@C+0"]]` |

- Trust a new version: add its exact ID to a clause.
- Distrust a version: remove it. Receipts that another listed kernel also checked stay
  valid if that kernel satisfies the clause.
- There are no wildcards and no deny-list: a kernel version is accepted only once it is
  named.
- The default policy is part of the signed list. A verifier's own policy (command line)
  replaces it, with the same format.

## Implicit trust and fixes

| Implicit trust | Fix |
|---|---|
| The lists built into the binary are used when no list is given | Keep, but every result prints the lists used: their `sequence` and `SHA-256` |
| An external list without signatures is used as given | **Refused by default.** An external list needs `--signers` (k of n); `--unsigned-lists` accepts it explicitly, and the result says so |
| RISC Zero's verifier checks the recursion control root that its library version ships with | The verifier checks the receipt's control root against the image entry's `risc0.control_root` |
| The browser verifier runs WebAssembly, JavaScript and lists served by the website | Documented (`docs/security.md`); the page also shows the lists' `sequence` and `SHA-256`, to compare with the CLI |
| `prove.sh` checks the `margin` binary against checksums in the script, from the website; it checks the ML-DSA signature only if OpenSSL supports it | Documented; affects the prover's machine, not soundness |
| The axiom policy is fixed in the guest | Shown in the entry (`axioms`) |
| Unknown statuses, formats or fields | Refused |
| The default `signers.json` (the release key) comes from the website | Trust on first use, documented; publish the key in more places |
