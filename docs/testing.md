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
through Margin's path (lean4export reader → canonical form → lean4export writer → nanoda).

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

No bad test is accepted on either path, and the two paths agree on every test. Declines
and refusals produce no receipt; they only cost completeness.
