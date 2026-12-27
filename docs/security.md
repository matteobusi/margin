# Security

Status: research preview. No external expert has audited Margin. Report a flaw in private, with
GitHub's "Report a vulnerability" on the repository's Security page; if that is not available, open an
issue that says only that you found one.

## What a reader trusts

| Trusted | Why it is believed | What removes or reduces it |
|---|---|---|
| RISC Zero's proof system and verifier (about 98 bits, conjectured) | its authors' analysis and audits | upstream's proofs |
| SHA-256, ML-DSA-87 | standards | |
| The kernel, nanoda: upstream at a pinned commit, with a patch of its input parser only | tests; its use by others | a second kernel; a proved kernel |
| Margin's code around the proved core: [the table](../shell/README.md#trusted) | tests; it is short | an audit |
| The Rust compiler, and Aeneas's translation of Rust to Lean | their use by others | |
| The entries of the release: which programs and environments are good | Lean's kernel checked the environments again; the build of the program is reproducible. Mathlib's entries are of its servers' compiled files: that their definitions are those of the source is not confirmed yet | compute them: [how](../shell/demo/README.md#full-check) |
| The verifier that runs, and on the website also the website and its host | | `margin verify`, or a build from source |
| The reader's own reading of the statement | the receipt shows all that it rests on; the website's notation says what each symbol stands for, and shows every term in full on request | |

**Not trusted:** the prover, their computer, Lake, Lean's elaborator, and the machine that made the
proof. The core, which decides what to accept, is [proved](../core/README.md) to follow the
[model](../model/README.md).

## What a receipt shows

A receipt, a file `.margin`, holds RISC Zero's receipt and what the owner publishes: the program's image ID; the environment's root;
the kernel; the hash of the owner's key; the module's name and the note; the theorems and
the definitions that their statements need; and the axioms. Not the proofs, nor the names or the number of
what is hidden.

The verifier accepts only RISC Zero's *succinct* receipts: the other kinds tell how long the run was.
That such a receipt shows nothing more rests on RISC Zero's randomized padding, which we did not verify
([notes](legacy/security.md#why-the-seal-is-zero-knowledge)). A receipt without a proof ("dev mode") never verifies.

## For who makes a receipt

- `margin-out/THEOREM/private` can hold the hidden proofs. Publish only `receipt.margin`.
- A machine that makes the proof sees the hidden proofs. Zero knowledge is towards readers.
- Whoever has `owner.key` can approve receipts in your name. Use the key for Margin only.
- `prove.sh` checks each file that it downloads against a SHA-256 that is in the script. So you trust the
  website that serves the script, with your project and your account on your computer.

## Known flaws

| Versions | Flaw |
|---|---|
| 0.0.1 to 0.0.9 | **Do not rely on their receipts.** In the last ones, a dishonest prover can leave out a definition that the environment uses and declare another with the same name, so a receipt can show a false statement as proved. The new code excludes it: the model covers this attack |
| 0.1.0-preview.1 to preview.3 | **Do not rely on their receipts, nor on what these versions accept.** Their RISC Zero, 3.1.0, had flaws with which a dishonest prover can make a receipt for a false statement ([GHSA-2hwm-f3w3-mqh4](https://github.com/risc0/risc0/security/advisories/GHSA-2hwm-f3w3-mqh4)). Since preview.4, Margin uses 3.2.0 and refuses all receipts of before |
