# A receipt to check

A theorem about a small definition, over Lean's `Init`, and its proof that stays hidden
([`Demo.lean`](../prover/tests/Demo.lean); here the source is public, so that you can compare). The
receipt shows `double_comm` and `double`. It does not show the private lemma `secret_helper`.
`margin prove` made it ([`../README.md`](../README.md), "Proving a theorem of your project").

**The keys here are public test keys**: 32 bytes `01` for the owner, `05` for the lists. So this
shows how checking works; it does not show who made the receipt.

## Quick check

In `shell/`, with Rust installed (no RISC Zero tools needed):

```sh
cargo run --release --bin margin-verify -- demo/config.json demo/receipt.bin demo/published.bin --lists demo
```

It must print `ACCEPTED`, the statements, and the axioms they use. Change one byte of `published.bin`
or `receipt.bin`: it must print `REFUSED`. (The test `verifier/tests/demo.rs` tries more changes.)

Here you trust `config.json` and the lists, which say that the program (`image`) and the environment
are good. They come from the prover, so this check alone is not enough.

## Full check

Compute them yourself, and use no file of the prover but the receipt and the statements. You need
Docker, [`rzup install`](https://dev.risczero.com/api/zkvm/install) and Lean 4.36.0 (through `elan`).
Go to the commit that made the receipt, as the program of a later one can differ:

```sh
git checkout $(git log -1 --format=%H -- shell/demo/receipt.bin)
cd shell
cargo run --release --bin margin-lists -- pin ../../margin-pins --module Init \
  --lean "$(elan run leanprover/lean4:v4.36.0 lean --print-prefix)/bin/lean"
cargo run --release --bin margin-verify -- ../../margin-pins/config.json demo/receipt.bin \
  demo/published.bin --pinned ../../margin-pins/pinned.json
```

`pin` builds the program in Docker, and lets Lean's kernel check all of `Init` again. It writes to a new
directory, `margin-pins`, next to the repository. It took 7 minutes on a laptop that had Docker's image and the crates already; the first
time can take an hour. It must print:

```
image db63c237ddcb2a42be7f9b031014c7b8a1a1f466111066919561896876741b62
environment 9bb7dfec72449345562f760d5aee65b0c5a9122c7a699153619d3ce9e161f4c4
```

What remains to trust is in "Trusted" in [`../README.md`](../README.md).

The lists expire on 2027-03-23: after that, the quick check refuses them. The pins do not expire.
