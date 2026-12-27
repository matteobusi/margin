# Margin

> *The proof fits in the margin, and stays there.*

**Show that your Lean 4 proof checks, and keep the proof private.** Margin runs a Lean kernel in a
zero-knowledge virtual machine (RISC Zero). It gives a receipt: one file that shows your theorem's statement
and hides its proof. Anyone can check it, in a browser: **<https://lean-margin.dev>**.

```text
theorem irrational_rpow_rational†1 :
    ∃ x0 x1, Irrational x0 ∧ Irrational x1 ∧ ¬Irrational (x0 ^ x1)
  axioms: propext, Quot.sound, Classical.choice
```

This is all that [one of the examples](shell/examples/README.md) says about the theorem and its proof. It is over Mathlib.

> **Research preview.** Not audited yet, and its formats will change: do not use it for claims that matter.
> Receipts of all versions before v0.1.0-preview.4 are not accepted any more, and
> [must not be relied on](docs/security.md#known-flaws).

## Try it

**Check a receipt** [in the browser](https://lean-margin.dev/#/examples), or
[on your computer](shell/demo/README.md), also without trust in any file of ours.

**Make a receipt** for a theorem of your Lake project (Lean 4.35.0, 4.36.0, 4.37.0 or 4.37.1, with or without Mathlib
of the same version; Linux on x86-64):

```sh
curl -fsSL https://lean-margin.dev/prove.sh | bash -s -- MODULE THEOREM
```

In a minute or two it checks the proof and shows what a reader will see. Then it asks before it makes the receipt, which
needs an NVIDIA GPU with 24 GB: from half a minute to an hour and a half on an RTX 4090. Your project does not leave
your computer.

**Or ask your coding agent:**

```text
Read https://lean-margin.dev/agent.md and follow it to make a Margin receipt for the theorem THEOREM (module MODULE) of this project.
```

## Formally verified

Margin's guarantees are theorems, proved in Lean about [a model of the protocol](model/README.md) with an attacker in
it. If a verifier accepts a receipt, then:

- **Soundness:** each statement shown was checked by each kernel that the receipt lists;
- **Truth:** if one of these kernels is sound and the library is true, the statements are true;
- **Approval:** the owner approved it, and every owner whose work it uses is named;
- **Zero knowledge:** it shows nothing of the proofs beyond what it lists.

The Rust code that decides what to accept is translated to Lean, and [proved to follow the model](core/README.md).
The proof of soundness [has a receipt](shell/examples/README.md) too.

**Not proved, so you trust it:** RISC Zero, SHA-256 and ML-DSA; the kernel (nanoda), its small adapter and the code
around the core, which are tested; the translation to Lean (Aeneas) and the Rust compiler; the lists of good programs
and environments. [`docs/security.md`](docs/security.md) has the details.

## Where to look

| You want | Read |
|---|---|
| the guarantees, exactly | [`model/MarginModel/Abstract/`](model/MarginModel/Abstract/), then "How to check it" in [`model/README.md`](model/README.md) |
| how the protocol works | [`docs/protocol.md`](docs/protocol.md) |
| the verified code | [`core/`](core/README.md) |
| the code that is not verified, line by line | the table in [`shell/README.md`](shell/README.md) |
| what you trust, and what a receipt shows | [`docs/security.md`](docs/security.md) |
| what comes next | [`docs/roadmap.md`](docs/roadmap.md) |

**Found a bug?** Open an issue; for a security flaw, use
[a private report](https://github.com/matteobusi/margin/security/advisories/new). The most useful thing to review is the
adapter that gives declarations to nanoda, [`shell/nanoda/src/`](shell/nanoda/src/): an error there could make a false
statement look checked.

## Build and test

You can build all [from source](shell/README.md#proving-a-theorem-of-your-project).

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
