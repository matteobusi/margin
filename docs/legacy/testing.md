# Testing the trusted code

Roadmap Phase 0, items 4 to 6. Results are from 2026-12-12 (nanoda `7aa17cf`, guest 0.0.8).

## Adversarial tests (`crates/kernel-nanoda/tests/adversarial.rs`)

`cargo test -p margin-kernel-nanoda --test adversarial`. A real prover input
(`double_comm` over Lean v4.36.0 `Init`), changed the way a cheating prover could:
19 cases, from a false statement with the real proof to a re-rooted environment. All are
rejected, except a changed definition that the proof does not unfold, which is accepted
with the changed body shown in the journal.

## Fuzzing (`fuzz/`)

```bash
cd fuzz && cargo +nightly run --example seeds        # seed corpora from the test inputs
cargo +nightly fuzz run -O <target> -- -max_total_time=600
```

| Target | Property | 2026-12-12 |
|---|---|---|
| `decl` | strict CE decoder accepts only encoder output; trusted decoder output re-encodes canonically | 3.7M runs, 5 min, no failure |
| `ndjson_roundtrip` | CE → lean4export writer (what nanoda reads in the guest) → reader gives the same declaration | 4.2M runs, 5 min, no failure |
| `journal` | journal and module journal decoding is canonical (one journal, one byte string) | 11.3M runs, 5 min, no failure |
| `prover_input` | input decoding is canonical; the checker (without the kernel) never panics | 0.3M runs, 5 min, no failure |

## Differential testing on the Lean Kernel Arena (`scripts/arena.sh`)

The [Lean Kernel Arena](https://arena.lean-lang.org/) test suite: exports that the
official Lean kernel accepts (good) or rejects (bad). Each runs through nanoda directly and
through Margin's path (lean4export reader → canonical form → nanoda records → nanoda). The
`records` column checks the patched input route (`third_party/NANODA.md`): every record
Margin hands nanoda equals nanoda's serde parse of the JSON line for it.

```bash
curl -LO https://arena.lean-lang.org/lean-arena-tests.tar.gz && mkdir t && tar -xzf lean-arena-tests.tar.gz -C t
scripts/arena.sh t
```

2026-12-12, 238 tests:

| Expected | nanoda | Margin | Tests |
|---|---|---|---|
| good | accept | accept | 138 |
| good | decline | reader refuses | 2 (`level-index-out-of-order`, `sparse-name-index`: valid export layouts Margin's reader does not take) |
| bad | reject | reject | 96 |
| bad | decline | decline | 2 |

Records route (0.0.9): the same verdicts, and the records were the same on every test that
Margin's reader takes (236; the 2 it refuses have no records).

No bad test is accepted on either path, and the two paths agree on every test. Declines
and refusals produce no receipt; they only cost completeness.

## Records route on whole environments (`records_equiv`)

`cargo run --release -p margin-envbuild --example records_equiv <env.cache | export.ndjson>`
runs the records-route equivalence check on every declaration of an environment.

| Environment | Declarations | Records | Result |
|---|---|---|---|
| Lean v4.36.0 `Init` | 58,547 | 6,265,328 | same |
| Mathlib 5d3d31c | 733,551 | 110,289,487 | same (3 min, 8 GB) |
