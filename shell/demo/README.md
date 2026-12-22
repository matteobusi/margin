# A receipt to check

A theorem about a small definition, and its proof that stays hidden
([`Demo.lean`](../prover/tests/Demo.lean); here the source is public, so that you can compare). The
receipt shows `double_comm` and `double`. It does not show the private lemma `secret_helper`.

**All keys here are public test keys** (see `../zkvm/host/tests/proof.rs`). So this shows how
checking works; it does not show who made the receipt.

## Quick check

In `shell/`, with Rust installed (no RISC Zero tools needed):

```sh
cargo run --release --bin margin-verify -- demo/config.json demo/receipt.bin demo/published.bin --lists demo
```

It must print `ACCEPTED`, the statements, and the axioms they use. Change one byte of `published.bin`
or `receipt.bin`: it must print `REFUSED`.

Here you trust `config.json` and the lists, which say that the program (`image`) and the environment
are good. They come from the prover, so this check alone is not enough.

## Full check

Compute them yourself from the sources **of the commit that made this receipt**: the program of a
later commit can differ, and then it has another image ID. To go there, in the top directory:

```sh
git checkout $(git log -1 --format=%H -- shell/demo/receipt.bin)
```

This needs Docker and
[`rzup install`](https://dev.risczero.com/api/zkvm/install), and it is slow: the build of the guest
took 64 minutes on a laptop.

Then, in `shell/`:

```sh
cd zkvm
MARGIN_REPRODUCIBLE=1 cargo test --release -p margin-host --test proof published_demo -- --ignored --nocapture
```

It builds the guest, and computes the image ID, the environment's root, the lists and `config.json`
again. They must equal the files here, and the receipt must be of them. Then it alters the receipt, the
leaves and the lists, and checks that each is refused.

What remains to trust is in "Trusted" in [`../README.md`](../README.md).

The lists expire on 2027-03-22: after that, `margin-verify` refuses them.
