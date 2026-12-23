#!/bin/sh
# Finite checks and the Lean induction step for the first version of StripEntropy.tex.
# The current version is checked by verify-entropy-lean.sh. Run from the project root after
# fetching Mathlib.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 check_entropy.py
if grep -n -E '\b(sorry|admit|native_decide|implemented_by|extern)\b|^[[:space:]]*(axiom|unsafe|opaque)[[:space:]]' A43/Frontier.lean; then
    echo "Forbidden token in A43/Frontier.lean" >&2
    exit 1
fi
lake env lean --version
lake build A43.Frontier
audit=$(printf 'import A43.Frontier\n#print axioms A43.Frontier.induction_step\n' | lake env lean --stdin)
printf '%s\n' "$audit"
if [ "$audit" != "'A43.Frontier.induction_step' depends on axioms: [propext, Classical.choice, Quot.sound]" ]; then
    echo "Unexpected dependencies" >&2
    exit 1
fi
echo "The finite checks and the Lean induction step passed."
