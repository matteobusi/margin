#!/usr/bin/env bash
# Check that third_party/nanoda_lib is byte-identical to upstream nanoda_lib at the pinned
# commit. Margin never patches the kernel; see third_party/NANODA.md.
set -euo pipefail
REV=$(sed -n 's/^- Commit: `\([0-9a-f]\{40\}\)`.*/\1/p' "$(dirname "$0")/../third_party/NANODA.md")
[ -n "$REV" ] || { echo "no commit in third_party/NANODA.md" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
git init -q "$tmp/up"
git -C "$tmp/up" fetch -q --depth 1 https://github.com/ammkrn/nanoda_lib "$REV"
mkdir "$tmp/tree"; git -C "$tmp/up" archive FETCH_HEAD | tar -x -C "$tmp/tree"
diff -r "$tmp/tree" "$(dirname "$0")/../third_party/nanoda_lib"
echo "third_party/nanoda_lib is identical to upstream $REV"
