# Margin

> *The proof fits in the margin, and stays there.*

**Show that a Lean 4 kernel accepts your proof, without showing the proof.** Margin runs a Lean
kernel in a zero-knowledge virtual machine (RISC Zero). It gives a receipt that shows your theorem
statements and hides their proofs. Anyone can check the receipt.

> **Status: research preview.** Margin is not ready for claims that matter. No external expert has
> audited it, its formats will change (no receipt made now stays valid), and receipts have been made
> only for a small demo without Mathlib.

> [!WARNING]
> **Known flaw in v0.0.9 and earlier: do not rely on their receipts.** A malicious prover can
> leave out a definition that an environment definition uses, and declare another one with the
> same name. For example, a private `Real.pi` can take the place of the one that `Real.sin` uses.
> The kernel then checks a statement that means something else than it seems to, so a receipt can
> show a false statement as proved. The receipt does not show that this was done. No release has
> a fix. The code in `core/` and `shell/` excludes this.

## What is proved

The protocol has a machine-checked model in Lean, with the attacker in it. If a verifier accepts a
receipt, then:

- **Soundness:** each statement shown was checked by each kernel that the receipt lists;
- **Truth:** if one of these kernels is sound and the environment is true, the statements are true;
- **Approval and attribution:** the owners approved it, and every owner whose work it uses is named.

And the receipt shows nothing of the proofs beyond what it lists (**zero knowledge**). The Rust code
that decides what to accept is translated to Lean and proved to follow this model.

**What you must still trust:** RISC Zero, SHA-256 and ML-DSA; the kernel (nanoda), its small adapter
and the code around the core, which are tested but not proved; the translation to Lean (Aeneas) and
the Rust compiler; the signed lists of good programs and environments.

## Where to look

| You want | Read |
|---|---|
| the guarantees, exactly | [`model/MarginModel/Abstract/`](model/MarginModel/Abstract/), then "How to check it" in [`model/README.md`](model/README.md) |
| how the protocol works | [`docs/protocol.md`](docs/protocol.md) |
| the verified code | [`core/`](core/README.md) |
| the code that is not verified, line by line | the table in [`shell/README.md`](shell/README.md) |
| what comes next | [`docs/roadmap.md`](docs/roadmap.md) |

**The most useful thing to review** is the adapter that gives declarations to nanoda:
[`shell/nanoda/src/`](shell/nanoda/src/). An error there could make a false statement look checked.

## Try it

**[Check a receipt](shell/demo/README.md)**: one command, and then a full check from the sources.

```sh
cd shell && cargo test --release                 # the checks, natively
cd zkvm && cargo test --release                  # the same program in the zkVM, without a proof
```

The second needs [`rzup install`](https://dev.risczero.com/api/zkvm/install). To make a proof and
verify it, see "Running" in [`shell/README.md`](shell/README.md).

The older command-line tool and the website are described in [docs/legacy.md](docs/legacy.md).

## License

- Author: Matteo Busi.
- Copyright: © 2026 Università Ca' Foscari Venezia.
- License: [MIT](LICENSE).

`third_party/nanoda_lib` is a modified copy of nanoda, by its own authors, under
[Apache-2.0](third_party/nanoda_lib/LICENSE).
