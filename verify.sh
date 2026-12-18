#!/bin/sh
# Run from the project root after fetching Mathlib.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A43
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
names=$(awk '/^#print axioms A43\./ {print $3}' Audit.lean | LC_ALL=C sort -u)
count=0
for name in $names; do
    line="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fx "$line" >/dev/null; then
        echo "Unexpected dependencies or missing theorem $name" >&2
        exit 1
    fi
    count=$((count + 1))
done
if [ "$count" -ne 111 ]; then
    echo "Expected 111 distinct dependency checks, got $count" >&2
    exit 1
fi
replay=$(lake env leanchecker -v A43)
printf '%s\n' "$replay"
for file in A43.lean A43/*.lean; do
    mod=$(printf '%s' "${file%.lean}" | tr '/' '.')
    if ! printf '%s\n' "$audit" | grep -Fx "auditing $mod" >/dev/null; then
        echo "Axiom audit missed $mod" >&2
        exit 1
    fi
    if ! printf '%s\n' "$replay" | grep -Fx "replaying $mod" >/dev/null; then
        echo "Kernel replay missed $mod" >&2
        exit 1
    fi
done
lake env lean --run DependencyAudit.lean
echo "All $count dependency checks and the A43 kernel replay passed."
