# nanoda_lib (unmodified upstream)

- Upstream: https://github.com/ammkrn/nanoda_lib
- Commit: `7aa17cf6d5aca6a298db935f5a317076db2d1e25` (mainline, 2026-11-30)
- License: Apache-2.0 (`nanoda_lib/LICENSE`)

`third_party/nanoda_lib` is a byte-for-byte copy of that commit (`git archive`), kept in
the repository for offline and reproducible builds. Margin does not patch, tune or
optimize the kernel: every change comes from upstream, by moving the pinned commit.
`scripts/check-nanoda.sh` checks the copy against upstream (CI runs it).

Margin talks to nanoda only through its public interface: the adapter in
`crates/kernel-nanoda` writes the declarations as a lean4export file
(`margin_canon::lean4export::write_ndjson`), parses it with
`nanoda_lib::parser::parse_export_file` and checks the user declarations with
`ExportFile::check_declar`.
