# The code around margin-core

`../core` decides; this code gives it what it needs from outside. Its proof
(`../core/lean/MarginCore/Real/Refinement.lean`) assumes a few things of this code. They are
listed here with the lines that must be true. **To audit this code, check the table.**

## Trusted

| Assumed (`Real/Host.lean`, `Real/Refinement.lean`) | Code to read |
|---|---|
| `Hashes`: the hash is SHA-256 | `sha256` in `run/src/lib.rs`; the crate `sha2` (in the guest, RISC Zero's patch of it) |
| `OutsideSays.receipt`, in the guest | `verified` in `zkvm/guest/src/main.rs`: `env::verify` |
| `OutsideSays.receipt`, in the verifier | `Received::receipt` in `verifier/src/lib.rs`: `Receipt::verify` |
| `OutsideSays.signed` | `signed` in `run/src/keys.rs`; the crate `ml-dsa` |
| `OutsideSays.lists_signed` | `Received::lists_signed`, and `read_lists` in `verifier/src/lists.rs` |
| `realGuest`: a good image commits a journal only if the check passes (A4) | `run` in `run/src/lib.rs`; `zkvm/guest/src/main.rs` |
| A7, for the kernel ID of nanoda: what `kernel_accepts` accepts is what nanoda accepts | `nanoda/src/lib.rs`, `nanoda/src/records.rs`; nanoda itself |
| A6: the lists are read as they were meant | `verifier/src/lists.rs` |

Four conditions go with the table:

- **An owner's key signs only Margin's approvals.** `OutsideSays.signed` says that each message
  that `signed` accepts is one. So make a new key for Margin, and use it for nothing else.
- **A7 must hold for any hints.** The prover gives nanoda hints (`Hint`), which go around the
  core. A kernel is sound only if no hint can make it accept a wrong declaration. (In Lean,
  `kernel_accepts` is a function of the declarations: read it as "some hints make nanoda accept".)

- **The configuration file is trusted.** It holds the list key and the kernels that a reader
  requires. A reader must not take it from the prover. The policy in the signed lists is not used.
- **The clock is right.** The verifier compares the lists' expiry with the computer's time.

The guest runs on a stack from the heap, with a guard zone below it. `zkvm/check-frames.py ELF`
checks that the two largest stack frames of the built guest are together smaller than the zone: run
it on each guest that is released.

Also trusted: `verifier/src/show.rs` and, on the website, `verifier/src/show/notation.rs` (what a reader sees), the Rust compiler, RISC Zero.

**Terms are tables** (`core/src/table.rs`), from Lean's export to nanoda and to the reader; no
code writes one as a tree. A term has one valid table, and `decl_ok` (proved) accepts no other. The
core calls it on the declarations of the module and of the environment; `run` on those opened from
dependencies; the verifier on those it shows. The adapter needs less: that each child is an earlier
node, which it checks itself. CE has no names of bound variables: nanoda gets the anonymous name,
which its checks do not read, and a reader sees `x0`, `x1`, …

## Not trusted

- `prover/`, `zkvm/host/`, `zkvm/prove/` and `zkvm/margin/`: they propose the input of a run. A wrong input is refused.
  (But whoever signs the lists trusts `prover/` for the environment root: see "The trust lists".)
- What a run reads that CE does not hold (`Hint`: recursors, counts, types of `Quot`): nanoda
  derives it again and compares.
- `postcard`, which carries inputs and leaves: the core encodes again all that it hashes. A
  wrong value is one that somebody could have sent.

## Proving a theorem of your project

[`prove.sh`](../web/public/prove.sh) downloads a release's files and does it all. From source,
`zkvm/margin/` does it in one command. It needs Lean, `rzup install`, and the guest that the trust
lists name, `margin-guest.bin` (`margin-lists pin` or `image` builds it):

```sh
cd zkvm && cargo install --path margin          # with a GPU: --features cuda
margin key owner.key                            # once: your key, for Margin only
cd YOUR-LAKE-PROJECT
margin prove MODULE THEOREM --guest margin-guest.bin --key owner.key --out NEW-DIR
margin prove MODULE,MODULE --all --guest …      # one receipt for all theorems of these modules
```

It builds the module, shows what a reader will see and which names stay hidden, runs the guest without
a proof, and then proves. **Publish only `NEW-DIR/receipt.margin`; `NEW-DIR/private` can hold the hidden
proofs.** The module's name, the note (`--note`) and your key's hash are public.

A reader sees the theorem and each definition that its statement needs. The project's lemmas that
the proof uses are checked and stay hidden. All that is not in the environment counts as the project's,
and is proved again: also a package's declarations, over Lean's `Init`. With `--env INDEX`, the
environment is another, for example Mathlib: `INDEX` is the `env.index` that `margin-lists` makes. It
has only hashes. The declarations themselves come from the project, and must be the same.

One receipt can show several theorems (`THEOREM THEOREM …`), of several modules. `--all` takes all that
somebody wrote in these modules, except `private` ones. **The receipt proves each theorem that it
shows. It does not say that they are all theorems of the module.**

Without a GPU, a proof takes hours. `--prepare` stops before it, and says how to make it on another
machine, and how to `pack` the result into a receipt. **That machine sees the hidden proofs.**

`margin verify NEW-DIR/receipt.margin` checks the receipt with the entries of this release
(`verifier/release/`), compiled into the program. It shows the theorems first, then the definitions that
give them their meaning. It only names the published declarations that cannot change that meaning
(theorems used in definitions, ways to decide a statement, and what only these use): `--full` shows
them too. The website runs the same code
(`verifier-wasm/`): there a reader also trusts the website.

The website first shows the terms **in usual notation** (`verifier/src/show/notation.rs`), and in full on request.
It has no Lean to read a text back, so this form hides nothing that can change the meaning: a line below each
declaration says what each symbol stands for, with its instance (`+ is HAdd.hAdd with instHAdd ℕ instAddNat`). It
leaves out only types and universe levels that the rest determines, and how an `if` decides its condition. A
test prints random terms and those of the published receipts, and a separate parser must find the same terms again.

**A receipt is one file** (`verifier/src/file.rs`): RISC Zero's receipt, and what the owner publishes.

`margin show NEW-DIR/receipt.margin` does the same check, and then has **your own Lean** write the statements
as usual in Lean: `x0 + x1 = x1 + x0`. It needs `elan`, and gets the Lean version of the receipt's
environment. If the environment has packages, give a Lake project that has them (`--project DIR`).

- Usual notation leaves things out, and an owner could use that: with an odd instance, `2 + 2 = 5` can
  be true. So `margin show` takes a text only if Lean reads it back as the same term. Otherwise it writes
  more of the term, and at last all of it. An instance of the owner's is always written.
- Lean's kernel checks the published definitions again. A theorem comes without its proof.
- The published declarations are data: no code of the owner runs.
- In addition to what `margin verify` needs, you trust your Lean and `zkvm/margin/src/{lean.rs,Show.lean}`.

## The trust lists

`lists/` makes them (A6). It keeps one file for each entry, in a directory `DIR` with `images/`,
`envs/` and `policy.json` (the default policy):

```sh
margin-lists env NEW-DIR --lean LEAN --module MODULE [--package URL@COMMIT] > DIR/envs/NAME.json
margin-lists image NEW-DIR --release NAME --since INSTANT                   > DIR/images/NAME.json
margin-lists make DIR --sequence N --not-after INSTANT                      # checkers, envs, manifest
margin-lists sign DIR --key PRIVATE-KEY --public LIST-KEY.json              # manifest.sig.json
```

`env` gives an entry only if:

- Lean's kernel accepts every declaration again, from the bytes of the export, in a new process
  that starts from an empty environment;
- for each declaration, the names and the axioms that `lists/Check.lean` finds there are those that
  the environment root commits. That program is the second tool: it shares no code with the first;
- the names are unique, `Ax` and the names that kernels expand literals into are defined, and no
  declaration is `unsafe` or `partial`;
- our nanoda accepts each nested block with exactly these names. `make` refuses an image whose
  kernel was not tested so on each listed environment.

The private key is a file with the 32-byte seed in hexadecimal, or OpenSSL's PEM.

`image` builds the guest itself, in `NEW-DIR`: from the committed files alone, in RISC Zero's Docker
image, which `zkvm/methods/docker-tag` names by its hash.

`env` also writes the environment's index, `NEW-DIR/env.index`. The tool also trusts
`prover/src/export.rs` to read each term as Lean does.

**Environments of packages.** With `--package`, for example
`https://github.com/leanprover-community/mathlib4@COMMIT`, MODULE is of that commit. The entry names it,
and the commit of each package in its `lake-manifest.json`. The tool gets these commits and builds them
from source. That takes hours for Mathlib. **It runs the code of the packages**: use a machine or an
account that has no secrets.

`--cache yes` takes Mathlib's build from its servers instead, and the entry says so (`rebuild`). Lean's
kernel still checks every declaration again, so no wrong proof can come in. But that the definitions
are those of the source is then not checked: a build from source, which must give the same root, does that.
`--export FILE` uses an export that is there already: whoever signs must know that it is of a clean build.

## Without the signed lists

Whoever does not trust the list key computes the two entries of a receipt, and pins them
(`docs/trust-lists-v2.md`, "Pinning and recheck"). In a checkout of the commit whose guest made the
receipt, with Docker, `rzup install` and Lean:

```sh
margin-lists pin NEW-DIR --lean LEAN --module Init
margin-verify NEW-DIR/config.json FILE.margin --pinned NEW-DIR/pinned.json
```

`NEW-DIR` must be outside the checkout. `pin` builds the guest, exports the module with all that it imports, and makes the same checks as
`env` and `image`. It reads nothing that Margin signed, and nothing of the receipt: if the receipt is
of another program or environment, `margin-verify` refuses it. The pins serve for each receipt of
that program and environment. They do not expire, and know of no revocation.

Give the program `lean` itself (`elan which lean`), of a Lean release that you trust: `config.json`
accepts that release, and this commit's kernel. Edit it for another policy.

For an environment of packages, run the command that its entry gives (`rebuild`), without `--cache yes`
to trust only the sources. `pin` also writes `env.index`, to prove over that environment, and `env.json`,
its entry.

## Limits

- CE is a draft, and so are the `postcard` files. No receipt made now stays valid.
- The verifier shows every term whole. One that is long because it repeats its parts is shown with
  the parts written once, under names. It does not show what changes no meaning: the reducibility
  hint of a definition, and whether a `let` is a `have`.
- One kernel, nanoda.
- The environment is opened with theorems as statements. A proof that unfolds a theorem
  of the environment is refused by nanoda.

## Running

```sh
cargo test --release                   # natively: nanoda, hashes, signatures, lists
LEAN=… cargo test --release -p margin-lists -- --ignored   # against Lean 4.36.0's kernel
cd zkvm && cargo test --release        # the guest in the zkVM's executor (needs `rzup install`)
cd zkvm && cargo test --release -p margin-host --test proof versions_agree -- --ignored    # a short proof (minutes)
cd zkvm && cargo test --release -p margin-host --test proof prove_and_verify -- --ignored  # a proof, and the verifier on it
```

Run `versions_agree` on each new machine before a long proof: the library and the prover must have
the same circuits, and a proof shows a difference only at its end. (So the circuits' crates are
pinned too.)

`prove_and_verify` passes: from Lean's export to a receipt that the verifier accepts, and altered
receipts, leaves and lists that it refuses. Its receipt is 224 kB. A CPU
with 8 threads needs about 7 hours for it. On an NVIDIA RTX 4090, after a build of 17 minutes:

| Run | Declarations in the environment | Cycles | Proof |
|---|---|---|---|
| the test `prove_and_verify` | 23 | 18 million | 23 s |
| [the demo](demo/README.md), over Lean's `Init` | 58,544 | 18 million | 33 s |
| Mathlib's `irrational_sqrt_two` | 1,160 | 648 million | 15 minutes |
| [Margin's own `soundness`](examples/README.md), over `Init` | 58,544 | 2,545 million | 81 minutes |
| the same, over Mathlib v4.36.0 | | 2,076 million | 51 and 75 minutes (two other machines) |

A run opens only the declarations that it needs, so a large environment costs little.

**On a GPU** (needs `nvcc`, CUDA 12): add `--features cuda`, and set `MARGIN_SEGMENT_PO2=21`.

**On another machine.** `margin-prove GUEST INPUT RECEIPT` proves the run of a guest given as a file.
It does not depend on Margin's code, so its GPU build (half an hour) is needed only once. Write the
input with the test `prepare`, or with `cargo run --release -p margin-host --example theorem -- EXPORT
NAME DIR` for one theorem of a Lean export; put the receipt next to it as `receipt.bin`; run
`prove_and_verify`, or the same command, to check it.

**The same image ID everywhere.** The guest holds paths of the machine that built it, so its image
ID depends on the machine. `MARGIN_REPRODUCIBLE=1 cargo build --release -p margin-guest-methods`
builds it in RISC Zero's pinned Docker image instead. To use guests built so on another machine, put
`margin-guest.bin` and `margin-tiny.bin` in a directory, and set `MARGIN_PREBUILT` to it. A machine
that proves is not trusted: check its receipt against an image ID that you built.
