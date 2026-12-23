# nanoda_lib (upstream + one input-boundary patch)

- Upstream: https://github.com/ammkrn/nanoda_lib
- Commit: `7aa17cf6d5aca6a298db935f5a317076db2d1e25` (mainline, 2026-11-30)
- License: Apache-2.0 (`nanoda_lib/LICENSE`)
- Patches: `third_party/nanoda-patches/*.patch`, which may touch `src/parser.rs` only

`third_party/nanoda_lib` is that commit (`git archive`) with the patches applied. It is
kept in the repository for offline and reproducible builds. `scripts/check-nanoda.sh`
fetches upstream, applies the patches, checks that they touch only the allowed file, and
checks that the result equals the copy. CI runs it.

Margin does not patch, tune or optimize the kernel: type checking, reduction, inductive
types and everything else outside `src/parser.rs` are exactly upstream. Every kernel
change comes from upstream, by moving the pinned commit and re-applying the patches.

## 0001-parser-records.patch (input boundary, performance)

In the guest, about 80% of the cycles went into writing an export file for nanoda
(`write_ndjson`) and into nanoda parsing it back with serde. Type checking was about 1%.
The patch lets the adapter hand nanoda the records that serde would have produced,
without the JSON text in between:

1. It makes the record types public (`ExportJsonObject`, `ExportJsonVal` and the structs and
   enums inside them). This changes visibility only.
2. It splits `go1(line)` into `serde_json::from_str(line)` followed by
   `go_record(record, line)`, which is the old body unchanged.
3. It moves the end of `parse_export_file` into `finish(parser)`, and adds
   `parse_export_records(records, config)`, which runs `go_record` on each record and then
   `finish`.

So a record takes the same code path, checks, back-reference assertions and `exit(2)`
declines as the line it stands for. The one difference is that the records route has no
`meta` line, and so no export-format version check. Margin builds the records from its
own canonical form, so there is no export file whose version could be checked.

The adapter of the current code is `shell/nanoda/src/records.rs`. It builds the records from
`margin-core`'s declarations; it has no such comparison with a JSON writer, and is to be read
(`shell/README.md`).

The adapter of the legacy code (`crates/kernel-nanoda/src/records.rs`) builds the records too. It is correct if
every record equals nanoda's serde parse of the JSON line that Margin's writer produces for
it. `records::check_equivalent` checks exactly that, record by record. It runs:

- in `tests/records.rs`, on what the checker hands the kernel for the test fixtures;
- in `scripts/arena.sh`, on every Lean Kernel Arena test (column `records`);
- with `examples/arena.rs equiv`, on Init and on Mathlib (see `docs/legacy/testing.md`).
