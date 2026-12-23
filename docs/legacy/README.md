# The legacy implementation (v0.0.9 and earlier)

> [!WARNING]
> **Known flaw in v0.0.9 and earlier: do not rely on their receipts.** A malicious prover can
> leave out a definition that an environment definition uses, and declare another one with the
> same name. For example, a private `Real.pi` can take the place of the one that `Real.sin` uses.
> The kernel then checks a statement that means something else than it seems to, so a receipt can
> show a false statement as proved. The receipt does not show that this was done. No release has
> a fix. The new code (`../core`, `../shell`) excludes this.

The code is in `crates/`, `zkvm/` and `spec/`. Nothing current uses it: neither the website nor `prove.sh`.
The other files of this directory describe it. [`roadmap.md`](roadmap.md) is the plan that led to the new code.

## Layout

```
crates/canon      canonical encoding, hashes, Merkle trees
crates/journal    public journal format
crates/checker    axiom policy, statement cone, kernel interface
crates/verify     receipt verifier (library + CLI)
crates/verify-wasm browser bindings for the verifier
crates/envbuild   builds env_root from an exported environment
zkvm/             RISC Zero guest + native host (separate workspace)
web/              browser app (Vite + TypeScript)
spec/             normative formats
scripts/          helper scripts (rename, etc.)
```

## Use

The easy way was a script, `web/public/prove.sh` up to commit `8e66769`. It downloaded `margin`, found Lean's exporter,
gets the environment cache, creates an owner key in `~/.margin`, pre-checks, and proves:

```bash
bash prove.sh [--check-only] [--anonymous] MyProject.Basic my_theorem
```

By hand, with the CLI:

```bash
margin keygen owner.key                          # pseudonymous prover key (once)
margin env cache mathlib.ndjson mathlib.cache    # environment cache (once per Mathlib version)
margin run --key owner.key mathlib.cache MyProject.MyFile receipt.bin my_theorem
margin verify receipt.bin                        # anyone: checks image ID and env_root
margin match receipt.bin mathlib.cache statement.ndjson my_theorem   # proves *your* statement?
margin claim --note "…" receipt.bin owner.key > claim.json           # authorship
margin verify --claim claim.json receipt.bin
```

Large developments (thousands of declarations): prove module by module. Every module gets
its own receipt, cached by content; the final receipt composes them and looks exactly
like a single-run receipt to verifiers.

```bash
margin build --check-only --cycles <env.cache> Main main.receipt thm1 thm2   # check everything, exact cost
margin build <env.cache> Main main.receipt thm1 thm2                          # prove (local CPU)
margin build --cluster http://localhost:8081 <env.cache> Main main.receipt thm1 thm2   # prove on GPUs
```

See [docs/composition.md](composition.md) and [docs/cluster.md](cluster.md).

`margin run` = `margin export` (`lake env leanexport`) + `margin prepare` + `margin check` (native,
milliseconds) + `margin prove` (zkVM). `leanexport` ships with Lean v4.35.0 and later; for older
toolchains, point `$MARGIN_EXPORTER` at a lean4export binary built for your Lean version.

## Build

```bash
cargo test --workspace                       # core crates
cd zkvm && cargo build --release -p margin-host --features kernel-nanoda   # the margin CLI (needs rzup)
cd web && npm ci && npm run wasm && npm run dev                         # web app
```

Release builds: see [docs/DEPLOY.md](DEPLOY.md) and `.github/workflows/release.yml`.
Security model: [docs/security.md](security.md). Roadmap to production: [docs/roadmap.md](roadmap.md). Environments (Mathlib): [docs/environments.md](environments.md). Measurements: [docs/m0-spike.md](m0-spike.md).

Rename the project:

```bash
scripts/rename.sh <slug> "Display Name"
```

Architecture: [DESIGN.md](DESIGN.md). Formats: [spec/](../../spec/).
