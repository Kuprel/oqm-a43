#!/bin/sh
# Run in the directory containing lakefile.toml after fetching Mathlib.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A43
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
for name in weight_eq background_apply background_trace background_psd entropy_le_qubits admissible_of_two_le boundary_lower scale_eq error_tends_to_zero counterexample refutation; do
    line="'A43.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fx "$line" >/dev/null; then
        echo "Unexpected dependencies or missing theorem A43.$name" >&2
        exit 1
    fi
done
lake env leanchecker -v A43
echo 'All eleven dependency checks and the A43 kernel replay passed.'
