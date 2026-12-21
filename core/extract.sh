#!/bin/sh
# Translate the crate to Lean. AENEAS: the directory of the pinned Aeneas release, with
# `charon` and `aeneas` (see README.md).
set -eu
cd "$(dirname "$0")"
PATH="${AENEAS:?}:$PATH"
charon cargo --preset=aeneas
aeneas -no-progress-bar -warnings-as-errors -backend lean margin_core.llbc -dest lean/MarginCore
mv lean/MarginCore/MarginCore.lean lean/MarginCore/Extracted.lean
rm margin_core.llbc
