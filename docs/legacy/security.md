# Security notes

> **Legacy.** This document describes the legacy implementation (`MOD1`/`JRN2`
> journals, authorship claims). The protocol being designed is in `docs/protocol.md` and
> does not keep compatibility with it; where the two differ, `docs/protocol.md` holds.

Status: pre-alpha. Nothing here has been audited.

## What a receipt reveals

A receipt is a RISC Zero **succinct** receipt (`InnerReceipt::Succinct`); the verifier
rejects every other kind (composite receipts reveal the segment count; fake dev-mode
receipts are disabled at build time with `disable-dev-mode`).

Its public claim (`ReceiptClaim`) contains:

| Field | Value in our receipts | Reveals |
|---|---|---|
| `pre` | image ID of the guest | which checker ran |
| `post` | `pc = 0`, memory root all zeros (normal halt) | nothing |
| `exit_code` | `Halted(0)` | that the check passed |
| `input` | zero digest | nothing |
| `output` | journal digest (+ empty assumptions) | the journal |

Checked on 2026-11-24 by decoding a real receipt (risc0-zkvm 3.1.0). The journal holds
the claimed statements, the definitions they depend on, `env_root`, the axioms used, the
checker name and the owner public key. It holds no proof term and no private lemma.

## Why the seal is zero-knowledge

The seal of a succinct receipt is a STARK for RISC Zero's recursion circuit, whose
witness includes the inner segment proofs. In risc0 3.x:

- `risc0-circuit-recursion/src/prove/witgen.rs` appends `ZK_CYCLES` (1024) rows of
  uniformly random field elements to the witness data columns before committing.
- `risc0-zkp/src/prove/poly_group.rs` evaluates committed polynomials on a shifted domain
  (`f(x) -> f(3x)`), so the opened points do not lie on the trace domain; with the random
  padding, the openings reveal nothing about the trace ("is zero knowledge so long as
  there is sufficient randomized padding").
- RISC Zero's README states perfect zero-knowledge with default parameters (98 bits of
  conjectured soundness).

We rely on RISC Zero's construction and analysis; we have not verified it independently.

## What you trust

1. **The checker** named by the image ID: our guest (decoder, policy, statement cone) and
   nanoda_lib. Open source, reproducible build, not formally verified. nanoda_lib is
   upstream at a pinned commit plus one patch to its input parser, which hands it records
   without JSON (`third_party/NANODA.md`; CI checks the patch and that it touches only
   `src/parser.rs`). Margin never patches the kernel itself.
2. **RISC Zero**: soundness of the STARK and the recursion circuit; correctness of the
   verifier library you run.
3. **`env_root`**: the environment declarations (checked by the official Lean kernel when
   Lean built them) and their transitive axiom sets (computed by `margin-envbuild`). Anyone
   can recompute it from the official release with `margin env root`.
4. **Your reading of the statement**: the checker proves the formal statement. Use
   `margin match` with your own statement file to be sure it is the statement you mean.
5. **The trust lists you verify against** (`checkers.json`, `envs.json`): today published
   by one maintainer. Rebuild the image IDs and environment roots yourself to remove this.
6. **The verifier you run.** With the CLI (`margin verify`), that is the release binary
   (check its signed checksums) or your own build. With the browser verifier, it is the
   WebAssembly, the JavaScript and the trust lists that the website serves: you trust the
   website and its host to serve the published files. For high stakes, use the CLI with
   lists you have checked.

You do not trust the prover, their machine, the elaborator, or Lake. With the CLI verifier
and your own lists, you do not trust the website either.

The roadmap to reduce this list is in [roadmap.md](roadmap.md).

## Rules for verifiers

- Never accept an image ID or an `env_root` from the prover. Use the published lists, or
  rebuild them.
- The `checker` text in the journal is informational only.
- An authorship claim (`margin claim`) proves possession of the owner key. It does not prove
  identity unless the key was linked to an identity independently.
- Check release binaries against the signed checksums (see "Release signatures").

## Post-quantum status

Margin uses no algorithm that a quantum computer breaks, except Ed25519 claims on old
receipts. Inventory (in the format of the NSA's "Immediate Actions to Push Toward
Post-Quantum", December 2026):

| Where | Algorithm | Post-quantum | Notes |
|---|---|---|---|
| Receipts (proof of the check) | RISC Zero STARK (hashes only: SHA-256, Poseidon2) | yes | No pairings or elliptic curves; we never wrap in Groth16. Not covered by CNSA 2.0, which lists no proof systems. 98 bits of conjectured soundness (RISC Zero). |
| `env_root`, Merkle proofs, declaration and journal hashes | SHA-256 | yes (128-bit against Grover) | CNSA 2.0 asks national security systems for SHA-384/512. We keep SHA-256: the zkVM accelerates only SHA-256, and SHA-384 in software would multiply the proving cost of every Merkle check. |
| Authorship claims, journal version 3 (checker 0.0.5 and later) | ML-DSA-87 (FIPS 204) | yes | The CNSA 2.0 signature parameter set. The journal holds the hash of the public key. |
| Authorship claims, journal versions 1 and 2 (checkers up to 0.0.4) | Ed25519 | **no** | Still verified, and labelled as forgeable by a quantum computer. The journal version fixes the scheme, so new receipts cannot be claimed with Ed25519. Re-prove to get a post-quantum owner. |
| Release binaries | SHA-256 checksums, signed with ML-DSA-87 | yes | See "Release signatures". |
| Website and downloads (TLS) | GitHub Pages / GitHub releases | depends on GitHub | Not configured by us. |

Owner keys: `owner.key` holds a 32-byte seed. ML-DSA-87 uses it as the FIPS 204 key
generation seed; Ed25519 (old receipts) used it as its secret key. A quantum attacker who
breaks an Ed25519 public key learns the Ed25519 signing scalar (a hash of the seed), not
the seed, so the ML-DSA key from the same file stays safe.

## Release signatures

Each release from v0.0.4 on has `SHA256SUMS-linux.ml-dsa-87.sig` and
`SHA256SUMS-macos.ml-dsa-87.sig`: ML-DSA-87 signatures (pure, empty context) over the
checksum files, made offline with the release key. Its public key is
[`release-signing.pem`](../../web/public/release-signing.pem) (also on the website). With
OpenSSL 3.5 or later:

```bash
openssl pkeyutl -verify -pubin -inkey release-signing.pem -rawin \
  -in SHA256SUMS-linux -sigfile SHA256SUMS-linux.ml-dsa-87.sig
sha256sum -c SHA256SUMS-linux
```

`prove.sh` checks the signature too when its OpenSSL supports ML-DSA, besides the
checksums pinned in the script.

## Known limitations

- Releases 0.0.1 to 0.0.7 are no longer accepted. Their guests used nanoda_lib from before
  upstream fixes [#93](https://github.com/ammkrn/nanoda_lib/pull/93) (rejects unsafe and
  partial declarations) and [#98](https://github.com/ammkrn/nanoda_lib/pull/98)
  (nested-inductive constructor shadowing). Their receipts must be re-proved.
- Release 0.0.8 is no longer accepted. Its guest did not detect a stack overflow (the
  zkVM has no guard pages, so deep recursion could overwrite other memory silently; see
  [guest-inventory.md](guest-inventory.md)). Its receipts must be re-proved with 0.0.9.

- nanoda_lib is not formally verified. A soundness bug would let a false theorem through.
  A second, independent checker (lean4lean) with a two-checker policy is planned.
- Axiom sets are computed outside the zkVM (part of `env_root`).
- Inductive declarations in the environment are trusted as exported; user inductives are
  re-checked by the kernel, including their constructors and recursors.
