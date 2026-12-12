#!/usr/bin/env bash
# Differential test on the Lean Kernel Arena test suite (roadmap Phase 0.6).
#
#   scripts/arena.sh <tests-dir>     (unpacked https://arena.lean-lang.org/lean-arena-tests.tar.gz)
#
# Runs every test through nanoda directly and through Margin's translation (see
# crates/kernel-nanoda/examples/arena.rs). Fails if Margin's path accepts a bad test, or if
# the two paths disagree on any test, or if Margin's nanoda records differ from nanoda's parse
# of the JSON lines (third_party/nanoda-patches/0001; column `records`). Declines (nanoda exit 2) and reader rejections are
# listed, not failures: they never produce a receipt.
set -uo pipefail
TESTS=${1:?usage: arena.sh <tests-dir>}
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cargo build -q --release -p margin-kernel-nanoda --example arena --manifest-path "$ROOT/Cargo.toml" || exit 1
BIN="$ROOT/target/release/examples/arena"
TIMEOUT=${ARENA_TIMEOUT:-600}
fail=0
printf '%-6s %-60s %-8s %-8s %-8s\n' expect test direct margin records
while IFS= read -r f; do
  case "$f" in */good/*) want=good ;; */bad/*) want=bad ;; *) continue ;; esac
  timeout "$TIMEOUT" "$BIN" direct "$f" >/dev/null 2>&1; d=$?
  timeout "$TIMEOUT" "$BIN" margin "$f" >/dev/null 2>&1; m=$?
  timeout "$TIMEOUT" "$BIN" equiv "$f" >/dev/null 2>&1; q=$?
  case $q in 0) rec=same ;; 4) rec=reader ;; 3) rec=DIFFERENT; fail=1 ;; *) rec="exit$q"; fail=1 ;; esac
  name=${f#"$TESTS"/}
  verdict() { case $1 in 0) echo accept ;; 1) echo reject ;; 2) echo decline ;; 4) echo reader ;; 124) echo timeout ;; *) echo "exit$1" ;; esac; }
  note=""
  if [ "$want" = bad ] && [ $m -eq 0 ]; then note="UNSOUND (margin accepts a bad test)"; fail=1; fi
  if [ "$want" = bad ] && [ $d -eq 0 ]; then note="$note nanoda accepts a bad test"; fi
  # Declined by nanoda (2) and refused by Margin's reader (4) both mean "no receipt".
  dd=$d; mm=$m; [ $dd -eq 4 ] && dd=2; [ $mm -eq 4 ] && mm=2
  if [ $dd -ne $mm ]; then note="$note DIFFERS"; fail=1; fi
  if [ $d -ne $m ] && [ $dd -eq $mm ]; then note="$note (both refuse)"; fi
  printf '%-6s %-60s %-8s %-8s %-8s %s\n' "$want" "$name" "$(verdict $d)" "$(verdict $m)" "$rec" "$note"
done < <(find "$TESTS" -name '*.ndjson' | sort)
exit $fail
