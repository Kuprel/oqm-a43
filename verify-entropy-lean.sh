#!/bin/sh
# Check the theorems of StripEntropy.tex in A43/Entropy and A43/Typical.
# Run from the project root after fetching Mathlib.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
if grep -n -E '\b(sorry|admit|native_decide|implemented_by|extern)\b|^[[:space:]]*(axiom|unsafe|opaque)[[:space:]]' A43/Entropy/*.lean A43/Typical/*.lean; then
    echo "Forbidden token" >&2
    exit 1
fi
lake build A43.Entropy.Main A43.Entropy.FixedTest
audit=$(lake env lean EntropyAudit.lean)
printf '%s\n' "$audit"
names=$(awk '/^#print axioms A43\./ {print $3}' EntropyAudit.lean | LC_ALL=C sort -u)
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
for file in A43/Entropy/*.lean A43/Typical/*.lean; do
    mods="$mods $(printf '%s' "${file%.lean}" | tr '/' '.')"
done
# The replay in an empty kernel runs next to the module replay.
deps=$(mktemp)
trap 'rm -f "$deps"' EXIT
lake env lean --run EntropyDependencyAudit.lean > "$deps" 2>&1 &
job=$!
# leanchecker replays exactly the modules it is given, so name every one.
replay=$(printf '%s\n' $mods | xargs -n 13 -P "${JOBS:-4}" lake env leanchecker -v)
printf '%s\n' "$replay"
for file in A43/Entropy/*.lean A43/Typical/*.lean; do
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
if ! wait "$job"; then
    cat "$deps" >&2
    exit 1
fi
cat "$deps"
lake env lean EntropyReferences.lean
echo "All $count dependency checks and the kernel replay passed."
