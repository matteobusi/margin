#!/usr/bin/env bash
# Check that third_party/nanoda_lib is upstream nanoda_lib at the pinned commit plus the
# patches in third_party/nanoda-patches, and that those patches touch only the allowed
# files (the input boundary, never the kernel). See third_party/NANODA.md.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
ALLOWED="src/parser.rs"
REV=$(sed -n 's/^- Commit: `\([0-9a-f]\{40\}\)`.*/\1/p' "$HERE/third_party/NANODA.md")
[ -n "$REV" ] || { echo "no commit in third_party/NANODA.md" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
git init -q "$tmp/up"
git -C "$tmp/up" fetch -q --depth 1 https://github.com/ammkrn/nanoda_lib "$REV"
mkdir "$tmp/tree"; git -C "$tmp/up" archive FETCH_HEAD | tar -x -C "$tmp/tree"
for p in "$HERE"/third_party/nanoda-patches/*.patch; do
  [ -e "$p" ] || continue
  # Every file the patch touches (old and new paths) must be on the allowlist.
  bad=$(grep -E '^(\+\+\+|---) ' "$p" | awk '{print $2}' | sed -E 's#^[ab]/##' | grep -v '^/dev/null$' | sort -u | grep -vxF "$ALLOWED" || true)
  [ -z "$bad" ] || { echo "$(basename "$p") touches files outside the allowlist: $bad" >&2; exit 1; }
  git -C "$tmp/tree" apply --whitespace=nowarn "$p"
  echo "applied $(basename "$p")"
done
diff -r "$tmp/tree" "$HERE/third_party/nanoda_lib"
echo "third_party/nanoda_lib is upstream $REV plus third_party/nanoda-patches"
