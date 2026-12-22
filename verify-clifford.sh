#!/bin/sh
# Check the Clifford strip refutation in A43/Clifford.
# Run from the project root after fetching Mathlib.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
if grep -n -E '\b(sorry|admit|native_decide|implemented_by|extern)\b|^[[:space:]]*(axiom|unsafe|opaque)[[:space:]]' A43/Clifford/*.lean; then
    echo "Forbidden token in A43/Clifford" >&2
    exit 1
fi
lake build A43.Clifford.Main
audit=$(lake env lean CliffordAudit.lean)
printf '%s\n' "$audit"
names=$(awk '/^#print axioms A43\./ {print $3}' CliffordAudit.lean | LC_ALL=C sort -u)
count=0
for name in $names; do
    line="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fx "$line" >/dev/null; then
        echo "Unexpected dependencies or missing theorem $name" >&2
        exit 1
    fi
    count=$((count + 1))
done
mods=""
for file in A43/Clifford/*.lean; do
    mods="$mods $(printf '%s' "${file%.lean}" | tr '/' '.')"
done
# leanchecker replays exactly the modules it is given, so name every one.
replay=$(lake env leanchecker -v $mods)
printf '%s\n' "$replay"
for file in A43/Clifford/*.lean; do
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
lake env lean --run CliffordDependencyAudit.lean
echo "All $count dependency checks and the Clifford kernel replay passed."
