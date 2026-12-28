# Environments

> **Partly legacy.** Parts of this document describe the legacy implementation
> (`assumed_id`, claims, the legacy `env_root` format). The protocol being designed is in
> `docs/protocol.md`; where the two differ, `docs/protocol.md` holds.

An environment is the trusted library your proof builds on, committed to by `env_root`
(see `spec/env_root.md`). Accepted environments are listed in `zkvm/host/lists/envs.json`.

| Environment | env_root | Declarations |
|---|---|---|
| Mathlib 5d3d31c (Lean v4.37.0-rc1) | `fb4484bb…7a67` | 733,551 |
| Lean v4.36.0 `Init` | `275127d9…bb19` | 58,547 |

## Getting the Mathlib environment

`margin prepare` / `margin run` need the environment as a cache file (1.8 GB for Mathlib).
Either download it from the release assets (then check its root with
`margin env root mathlib.cache`), or build it yourself:

```bash
git clone https://github.com/leanprover-community/mathlib4 && cd mathlib4
git checkout 5d3d31c
lake exe cache get
lake env leanexport Mathlib > mathlib.ndjson       # ~28 min, 13 GB RAM, 6.4 GB
margin env cache mathlib.ndjson mathlib.cache         # ~4 min, 9.5 GB RAM
margin env root mathlib.cache                         # must print fb4484bb…7a67
```

## The exporter

Environments and your project are exported with `leanexport`, the exporter shipped with
Lean from v4.35.0 on. It replaced the standalone
[lean4export](https://github.com/leanprover/lean4export), which upstream deprecated. For
v4.35.0, v4.36.0 and v4.37.0-rc1 the two write byte-identical exports (checked on `Init`
and on Mathlib 5d3d31c), so the published `env_root` values did not change. Their writers
differ in one rule: lean4export skips `partial` declarations and leanexport keeps them.
Lean gives that safety only to the internal `f._unsafe_rec` code of a `partial def`, which
no kernel term refers to, and the checker rejects such declarations anyway.

Toolchains before v4.35.0 (the Mathlib 8f9d9cf environment, Lean v4.28.0) have no
`leanexport`; for them use lean4export `df81913`, built with that toolchain. `prove.sh`
does this on its own.

## Your project

Your Lake project must use the same Mathlib commit (and so the same Lean toolchain). Any
library declaration in your export that differs from the environment is reported by
`margin prepare` ("different Lean or Mathlib version?").

## Cost

A theorem only pulls in what it uses. `infinitely_many_primes` needs 219 of Mathlib's
733,551 declarations (200 full, 19 statement-only): a 137 KB prover input and 30.7M guest
cycles, about an hour of CPU proving on 16 cores. Larger tactic proofs (simp, norm_num,
omega) produce larger terms and cost more; run `margin execute` first to see the cycle count.
