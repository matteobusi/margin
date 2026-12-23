# Margin

> *The proof fits in the margin, and stays there.*

**Show that a Lean 4 kernel accepts your proof, without showing the proof.** Margin runs a Lean
kernel in a zero-knowledge virtual machine (RISC Zero). It gives a receipt that shows your theorem
statements and hides their proofs. Anyone can check the receipt.

> **Status: research preview.** Margin is not ready for claims that matter. No external expert has
> audited it, and its formats will change: no receipt made now stays valid.

> [!WARNING]
> **Do not rely on receipts of versions 0.0.1 to 0.0.9.** With them, a dishonest prover can show a false
> statement as proved ([known flaws](docs/security.md#known-flaws)). The code in `core/` and `shell/` is new, and
> excludes this.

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
the Rust compiler; the lists of good programs and environments. [`docs/security.md`](docs/security.md) has the details.

## Where to look

| You want | Read |
|---|---|
| the guarantees, exactly | [`model/MarginModel/Abstract/`](model/MarginModel/Abstract/), then "How to check it" in [`model/README.md`](model/README.md) |
| how the protocol works | [`docs/protocol.md`](docs/protocol.md) |
| the verified code | [`core/`](core/README.md) |
| the code that is not verified, line by line | the table in [`shell/README.md`](shell/README.md) |
| what you trust, and what a receipt shows | [`docs/security.md`](docs/security.md) |
| what comes next | [`docs/roadmap.md`](docs/roadmap.md) |

**The most useful thing to review** is the adapter that gives declarations to nanoda:
[`shell/nanoda/src/`](shell/nanoda/src/). An error there could make a false statement look checked.

## Try it

**Check a receipt**: [in the browser](https://lean-margin.dev/#/examples), or
[on your computer](shell/demo/README.md), also without trust in any file of ours.

**Make a receipt** of a theorem of your Lake project (Lean 4.35.0, 4.36.0 or 4.37.0-rc1; Linux on x86-64):

```sh
curl -fsSL https://lean-margin.dev/prove.sh | bash -s -- MODULE THEOREM
```

It shows what a reader will see and tries the check, in a minute or two. The receipt itself needs an
NVIDIA GPU with 24 GB: from half a minute to about an hour on an RTX 4090. Your project does not leave your
computer. (This needs the files of the release `v0.1.0-preview.1`. Until it is published, build `margin`
[from source](shell/README.md#proving-a-theorem-of-your-project).)

**Or ask your coding agent:**

```
Read https://lean-margin.dev/agent.md and follow it to make a Margin receipt for the theorem THEOREM (module MODULE) of this project.
```

**Run the tests:**

```sh
cd shell && cargo test --release                 # the checks, natively
cd zkvm && cargo test --release                  # the same program in the zkVM, without a proof
```

The second needs [`rzup install`](https://dev.risczero.com/api/zkvm/install).

`crates/`, `zkvm/` and `spec/` are the old code (versions up to 0.0.9), and
[`docs/legacy/`](docs/legacy/README.md) describes it.

## License

- Author: Matteo Busi.
- Copyright: © 2026 Università Ca' Foscari Venezia.
- License: [MIT](LICENSE).

`third_party/nanoda_lib` is a modified copy of nanoda, by its own authors, under
[Apache-2.0](third_party/nanoda_lib/LICENSE).
