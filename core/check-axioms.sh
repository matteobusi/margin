#!/bin/sh
# In a Lean project with an `Axioms.lean`: every result printed there uses Lean's standard
# axioms only.
set -eu
out=$(lake env lean Axioms.lean)
echo "$out"
echo "$out" | grep -q "depends on axioms\|does not depend" || { echo "no results"; exit 1; }
bad=$(echo "$out" | tr '\n' ' ' | grep -o '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' |
  grep -vx 'propext\|Classical.choice\|Quot.sound' || true)
[ -z "$bad" ] || { echo "other axioms: $bad"; exit 1; }
