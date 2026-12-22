# Roadmap to a production Margin

> **Partly legacy.** Parts of this document describe the legacy implementation
> (`assumed_id`, claims, the legacy `env_root` format). The protocol being designed is in
> `docs/protocol.md`; where the two differ, `docs/protocol.md` holds.

Status: draft, 2026-12-11. Margin is pre-alpha and unaudited (`docs/security.md`).

A Margin receipt may back a high-stakes claim, so the goal is to shrink the trusted
computing base (TCB) and to replace trust with evidence: first reproducibility and
testing, then independent redundancy, then machine-checked proofs.

This file covers the core (guest, kernels, verifier). Trust-list publication, the website
and operations live outside this repository; their milestones appear here only where the
core depends on them.

**Production** means Phases 0, 1, 2 and 4 are done. Phase 3 (verified kernel, verified
proof system) depends on upstream work and improves on production; it does not gate it.

## The TCB today

| # | Component | Size / origin | Assurance today |
|---|---|---|---|
| T1 | Guest logic: `crates/canon`, `crates/checker`, `crates/journal`, `crates/kernel-nanoda`, `zkvm/methods/guest` | ~4.6k lines of ours, ~45 unit tests | reviewed, reproducible build |
| T2 | Kernel: nanoda_lib | upstream, pinned; kernel unmodified, one parser-only patch (`scripts/check-nanoda.sh`) | upstream tests, none of ours beyond `nanoda_exports.rs` |
| T3 | Guest runtime: `risc0-zkvm-platform` | upstream 2.2.3 **with a local allocator patch** | none |
| T4 | Guest dependencies | `hashbrown`, `sha2` (RISC Zero fork), risc0 crates; 173 packages in the guest lockfile | lockfile pinned, not reviewed |
| T5 | Proof system: RISC Zero 3.1 STARK, recursion circuit, verifier | upstream | ~98 bits conjectured; upstream audits |
| T6 | Verifier: `crates/verify` (native), `crates/verify-wasm` (browser) | ours + risc0 verifier | tested end to end |
| T7 | Trust lists: `checkers.json` (image IDs), environment roots | one maintainer | reproducible, not independently rebuilt |
| T8 | Environment: Lean-checked library, axiom sets from `margin-envbuild` | Lean + ours | recomputable with `margin env root` |
| T9 | The reader: mapping the formal statement to the intended one | human | `margin match` |

A forged claim (receipt for a statement that was not checked) can come from T1, T2, T3/T4
(miscompilation or memory corruption in the guest), T5, T6 or T7. Of these, T1 is ours,
small, and the most practical to verify formally.

## Phase 0 — Shrink and harden (weeks)

Exit criterion: every trusted component is either byte-identical to upstream or ours and
covered by adversarial tests; the image IDs and environment roots of the
trusted lists are reproduced by a second party (`--recheck`).

1. **Stock allocator.** Drop `third_party/risc0-zkvm-platform` and the `[patch.crates-io]`
   entry; use upstream TLSF. Costs about 18% of guest cycles. Same principle as nanoda:
   no local patches in trusted code. If the cost matters, upstream the allocator instead.
2. **Guest inventory.**
   - List every `unsafe` block reachable from the guest (today: the stack switch in
     `zkvm/methods/guest/src/main.rs`, plus dependencies). Document each invariant.
   - `cargo tree` of the guest: remove what the guest does not need; review the remainder
     (`cargo vet` or `cargo crev`); CI fails on any lockfile change without review.
   - The release build runs `check-frames.py` on the guest: the two largest stack
     frames are together smaller than the guard zone.
   - CI asserts the release image is built with `disable-dev-mode` and without
     `unsound-skip-typecheck` (the image ID already pins this; add the explicit check).
3. **Independent rebuilds.** Anyone can rebuild the guest image ID and each `env_root`
   from the sources that the verifier release names, and pin the result; `margin verify --recheck` does it
   for one receipt (`docs/trust-lists-v2.md`, "Pinning and recheck"). The lists are
   signed by one Margin key; there are no other signers. Margin defines the format and
   `crates/verify` checks it; the lists themselves live elsewhere.
4. **Adversarial tests for T1.** A negative suite, each case expected to be rejected:
   - claim whose statement differs from the checked declaration;
   - shadowed and duplicate names, between user, dependency and environment declarations;
   - user axioms, `sorry` (`sorryAx`) reached directly or through the environment or a
     dependency, unsafe and partial declarations;
   - bad or partial Merkle openings, wrong `env_root`, wrong `assumed_id`;
   - a definition opened only as a statement but needed by a public statement
     (`HiddenStatementDependency`);
   - truncated, trailing-garbage and non-canonical encodings.
5. **Fuzzing.** `cargo fuzz` targets: `ProverInput::decode`, the canonical decoder,
   `encode ∘ decode = id` on accepted inputs, and `write_ndjson` → nanoda parser →
   compare with the canonical term.
6. **Differential testing.** The same developments through (a) the official Lean kernel
   natively, (b) nanoda natively, (c) the full Margin pipeline. All three must agree on
   accept/reject; include Lean's own kernel test corpus and known-bad exports.
7. **Pinned upstreams, moved only for cause.** Every trusted upstream stays pinned to an
   exact, reviewed version; the pin moves only for a soundness or security fix, or for a
   change Margin needs. Chasing the latest version would mean new trusted code, a new
   image ID and re-proving at every release, with each move a fresh review burden.
   Today only nanoda's pin is checked (`scripts/check-nanoda.sh`, byte-identity with the
   pinned commit). The risk of pinning is missing a fix: releases 0.0.1–0.0.7 shipped
   without upstream soundness fixes (nanoda #93, #98) and had to be revoked.
   - **Inventory** (`third_party/UPSTREAMS.md`): for each trusted upstream, the pinned
     version, why it moved last, and who reviewed it. The list: nanoda_lib, the risc0
     crates in the guest and verifier (`risc0-zkvm`, `risc0-zkvm-platform`, circuits,
     verifier), RISC Zero's `sha2` fork, the risc0 Rust toolchain that builds the guest,
     `hashbrown`, the ML-DSA and SHA-256 code in the verifier, and the Lean toolchain,
     whose `leanexport` produces environments (lean4export only for toolchains before
     v4.35.0).
   - **Pin checks.** Extend the `check-nanoda.sh` idea to every vendored or patched
     source; `Cargo.lock` with checksums and `--locked` builds cover crates.io; the image
     ID covers the guest as a whole.
   - **Triage every upstream change.** Upstream does not always label soundness fixes as
     advisories, so waiting for advisories is not enough. A scheduled job lists new
     upstream commits and releases since each pin (nanoda is small enough to read every
     commit) plus advisories (`cargo audit`, GitHub advisories for risc0, Lean kernel
     issues), and opens an issue. Each change is classified: soundness, security, or
     neither. The classification is recorded in `UPSTREAMS.md`.
   - **Moving a pin.** A reviewed diff between the two versions, and the Phase 0.4–0.6
     suites pass.
   - **Response to a soundness fix.** As soon as possible, with manual approval:
     automation prepares the pin move, the build and the new image ID; the maintainer
     approves the release and the revocation of the affected image IDs. Releases
     made for other reasons mark the old image ID superseded, and its receipts stay
     valid. This needs the entry statuses from Phase 4.
8. **Docs.** `docs/security.md` says "you do not trust ... the website". That holds for
   the CLI verifier, not for the browser verifier, which runs wasm and lists served by
   the site. Fix the wording; add an "assumptions" list that matches the TCB table above.

## Phase 1 — Kernel diversity and fewer translations (months)

Exit criterion: a single kernel bug is not enough to forge a receipt that the default
verifier policy accepts.

1. **Two kernels.** (Design v2: one image contains several kernels; each run checks with
   the kernels the prover chooses, and the journal records them; see `docs/protocol.md`
   and `docs/kernels.md`. The text below is the earlier two-receipt plan.) The verifier
   accepts a module only if receipts from two
   independent kernels, over the same input commitment, both pass. Candidates: nanoda,
   the official Lean C++ kernel compiled for riscv32, lean4lean once it runs in the guest.
   This generalizes milestone M6 (`DESIGN.md`: lean4lean, two-checker policy), which
   need not wait for lean4lean. Cost: roughly 2× cycles. Needs: a journal field binding the input commitment, so two
   receipts provably cover the same declarations; the policy in `crates/verify`.
2. **Fewer translation layers.** Between the committed term and the checked term there is
   the canonical decoder and `lean4export::write_ndjson` (1,020 lines), then nanoda's
   parser. Either feed nanoda the canonical form directly through a thin, verified
   adapter, or prove (Phase 2) that the export round-trips. Each translation is a place
   where the checked term can differ from the claimed one.

## Phase 2 — Formal verification of Margin's code (months)

> **State, 2026-12-22.** The spec is the model (`model/`). The new crate `core/` has the checks
> of the guest and of the verifier, the syntax, the encoders and the hash inputs, proved against
> it (`MarginCore.real`): items 2.4.1–2.4.4 and 2.4.6, but for the `lean4export` writer, which
> is not needed with nanoda. `shell/` has the zkVM program, the nanoda adapter (2.4.5: tested,
> not proved) and the verifier. CI checks the proofs and the translation (2.5). This code
> replaces the legacy guest when CE is final (terms with sharing) and its cost is measured on
> large developments.

Exit criterion: a Lean theorem that a valid journal implies the stated guarantee, under
explicit assumptions on the kernel, hash and proof system; the guest code proved to
implement the spec.

1. **Spec in Lean** (`spec/lean/`). Define journal validity:
   > for journal J with `env_root` R and kernel K: there exist user declarations D such
   > that K accepts D over the environment committed by R, each claim in J is a theorem
   > of D with exactly the stated type, and its axioms are a subset of the allowed set
   > and equal to J's `axioms`.

   Plus composition: module receipts with `assumed_id` combine into the same guarantee.
   Assumptions are axioms: kernel soundness (if K accepts, the declaration is well-typed),
   collision resistance of SHA-256, STARK soundness.
2. **Choose the route to verified code.** Decided 2026-12-14: Rust → Aeneas for now;
   Lean-first stays the long-term preference, revisited after the spike in 2.3
   (`docs/trusted-core.md`). The options:
   - **Rust → Aeneas → Lean.** Keep the Rust guest and prove its Lean translation
     against the spec. Works with today's guest and toolchain. Trusts Charon/Aeneas's
     model of Rust, and rustc/LLVM.
   - **Lean → executable.** Write the guest logic in Lean, prove it there, and run the
     compiled Lean in the guest. What is proved is what runs; no translation model. Trusts
     the Lean compiler (to C) and runtime, and the C compiler; the trusted code must not
     use `@[extern]`, `@[implemented_by]` or `unsafe` outside a small audited shell
     (I/O, the SHA-256 accelerator, `env::verify`). Needs Lean-compiled code running on
     riscv32 in the zkVM, which lean4lean (M6, Phase 3) needs too.
   No verified compiler exists for either route.
3. **Spike: Lean in the guest.** Build the Lean runtime and a small compiled Lean
   program for the risc0 riscv32 target; measure cycles and memory on the claim and
   Merkle code. It decides 2.2 and unblocks lean4lean.
4. **Prove the code against the spec.** On the Aeneas route, expect refactoring: Aeneas
   handles a subset of safe Rust, so hash maps (`hashbrown` with `FxHasher`) need a model
   or a swap for ordered maps in the verified core, and trait objects and closures
   (`verify_dep`, `phase_hook`) move to the edge. On either route, in order:
   1. claim and statement extraction and journal commit (`checker/src/run.rs`): the
      forgery path;
   2. axiom policy and axiom-set computation (`policy.rs`, `run.rs`);
   3. Merkle opening verification (`canon/src/merkle.rs`) against an abstract
      collision-resistant hash;
   4. canonical decoder/encoder (`canon/src/encode.rs`, `wire.rs`): round trip and
      injectivity; the `lean4export` writer, unless Phase 1.2 removed it;
   5. kernel use (`kernel-nanoda`): every user declaration is passed to the kernel, and
      the names and count match.
   6. the verifier's journal decoding and acceptance logic (`crates/journal`,
      `crates/verify`).
5. **Keep the proof alive.** CI re-checks the proofs (and re-runs the translation, on the
   Aeneas route); a guest change that breaks them does not ship.

## Phase 3 — Kernel and proof system (depends on upstream)

1. **Verified kernel.** Move to lean4lean when it is complete and proved against a
   formal Lean type theory (Carneiro's metatheory). Blocked on running Lean-compiled code
   in riscv32, which milestone M6 (`DESIGN.md`) also needs. Until then: redundancy
   (Phase 1), not verification.
2. **STARK and circuits.** Track and, if possible, contribute to RISC Zero's formal
   verification of circuit determinism and the verifier; read their audit reports.
   Evaluate verified-circuit work (e.g. Verified-zkEVM's Clean) for applicability.
3. **Parameters.** Prefer settings with proven rather than conjectured soundness, or a
   higher conjectured margin, for production receipts; record the choice in the journal
   or the image ID list.
4. **Verifier.** The native verifier is the reference. For the browser verifier, publish
   wasm and list hashes out of band (SRI-style) so users can pin them.

## Phase 4 — Production operations (in parallel, mostly outside this repository)

- External audits: the guest, the Lean spec, the trust-list process.
- Security policy and bug bounty.
- Frozen, versioned spec (journal, CE, `env_root`), with a compatibility policy.
- Revocation: signed, expiring trust lists; entry statuses (accepted, deprecated,
  revoked); re-proof or upgrade receipts, so a found bug is contained without silently
  invalidating everything. The 0.0.1–0.0.7 retirement is the first real case.
- Keys: release key offline or in an HSM, a backup, a rotation procedure.

## Target TCB

| Today | Target |
|---|---|
| Our guest code, unverified | proved against a Lean spec |
| One kernel, unverified | k-of-n independent kernels; later lean4lean |
| Patched allocator | stock upstream |
| Trust lists from one maintainer | the same, plus reproducible rebuilds that anyone can pin (`--recheck`) |
| RISC Zero, conjectured soundness | same, plus audits and upstream verification |
| Reading the statement | `margin match`, or importing the journal on the Lean side |

What stays trusted: SHA-256 and the STARK assumptions, the Rust/LLVM toolchain (mitigated
by reproducible builds), independence of the kernels, Lean having checked the
environment, and the reader.

## First steps

1. Revert the allocator (Phase 0.1).
2. Upstream inventory and change triage (Phase 0.7), before the next release.
3. Adversarial test suite for the claim and decoding paths (Phase 0.4).
4. Lean spec of journal validity (Phase 2.1): needed for verification anyway, and it
   states exactly what a receipt guarantees.
5. Lean-in-the-guest spike (Phase 2.3), to choose the verification route.

## Decisions

| Date | Decision |
|---|---|
| 2026-12-11 | Upstreams stay pinned; a pin moves only for a soundness or security fix, or a needed change (Phase 0.7). |
| 2026-12-12 | Two kernels must agree (Phase 1.1). Superseded in part on 2026-12-15: the goal; the default policy is nanoda until con-ron's cost is down. |
| 2026-12-12 | Rebuilders: one (the maintainer) to start; raise when others join (Phase 0.3). |
| 2026-12-12 | Soundness fixes: released as soon as possible, with manual approval (Phase 0.7). |
| 2026-12-12 | Production needs Phases 0, 1, 2 and 4; Phase 3 is deferred. |
| 2026-12-12 | Groth16 wrap (old M8) dropped. |
| 2026-12-14 | Verification route: Rust → Aeneas for now; Lean-first revisited after the Lean-in-the-guest spike (Phase 2.2). |
| 2026-12-14 | One image with several kernels (nanoda, con-ron); journal records the kernels; verifier policy is an allow-list of exact kernel IDs (Phase 1.1). |
| 2026-12-14 | Default kernel policy: nanoda, until con-ron's cycle cost is down. |
| 2026-12-14 | Input path: CE stays the committed format; con-ron gets NDJSON from a proved writer (Phase 1.2). |
| 2026-12-14 | Trust lists format 2; unsigned external lists refused by default (`docs/trust-lists-v2.md`). |
| 2026-12-14 | The browser verifies only. |
| 2026-12-15 | Review fixes: cone through dependencies, absence proofs, salted private roots (`docs/protocol.md`). |
| 2026-12-15 | Kernel IDs gain a `config` hash; environment entries gain `checked_by`, exporter commit and Lake packages; policy gains `env_require`. |
| 2026-12-15 | Trust lists expire after 90 days (`not_after`); releases carry `min_sequence`. |
| 2026-12-15 | Next design session: environment receipts (con-ron's cost on large environments). |
| 2026-12-21 | Phase 2 starts from the protocol model, in a new crate `margin-core` that only checks what the prover proposes; Aeneas is pinned to one release. |
