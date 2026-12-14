#!/usr/bin/env bash
# Run from the repository root with "lake env bash audit/verify.sh".
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/Crystal"
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version
for unit in Geometry Counting Shell Formula Network HexSites; do
    echo "Checking Crystal.$unit"
    lean -DwarningAsError=true -o "$work/Crystal/$unit.olean" "Crystal/$unit.lean"
done
lean -DwarningAsError=true -o "$work/Crystal.olean" Crystal.lean | tee "$work/check.log"
grep -Fqx "'Crystal.A403066' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/check.log"
grep -Fqx "'Crystal.origin_hex' does not depend on any axioms" "$work/check.log"
lean --run audit/Replay.lean
python3 audit/check.py
