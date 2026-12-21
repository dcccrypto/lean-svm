#!/bin/bash
# Repro: an entry that calls Math.mulDiv64Ceil fails `lean-svm build --certify`; the same entry with
# Math.mulDiv64 certifies. Uncertified `lean-svm build` succeeds for both.
cd "$(dirname "$0")/.."
lake build Examples.CeilProbe lean-svm >/dev/null || exit 1
for e in ceilEntry floorEntry; do
  printf '%-12s ' "$e"
  lake exe lean-svm build Examples.CeilProbe Examples.CeilProbe.$e -o build/$e.so --certify 2>&1 |
    grep -E "compile error|refinement" | sed 's/^ *//' | cut -c1-160
done
