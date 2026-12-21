#!/usr/bin/env bash
# Build DSL entries with `lean-svm build --certify` and require CERTIFIED.
#   scripts/check-dsl-entries.sh          demo entries + hand-written baselines, then LiteSVM A/B rows
#   scripts/check-dsl-entries.sh --all    also every `def *Entry (input : Ptr)` in LeanSVM/Verify/Dsl*Test.lean
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
lake build LeanSVM.Verify.VerifiedHandlerTest LeanSVM.Verify.VerifiedCpiHandlerTest Examples.DslHandBaseline lean-svm >/dev/null

# Entries that are known not to certify, with the reason. A known entry that certifies fails the
# script too, so the list cannot go stale.
#   loggedWithdrawEntry: Math.mulDiv64Ceil (bpsCeil) is rejected by the lowering replay
#   (helperRet on its exact-division return paths). Math.mulDiv64 certifies.
KNOWN_FAIL=" loggedWithdrawEntry "

fail=0
cert() { # module decl out
  local log; log=$(lake exe lean-svm build "$1" "$2" -o "build/$3.so" --certify 2>&1) || true
  local known=0; [[ "$KNOWN_FAIL" == *" ${2##*.} "* ]] && known=1
  if grep -q "refinement *: CERTIFIED" <<<"$log"; then
    printf '  %-40s %6s B  CERTIFIED  %s\n' "$3" "$(wc -c < "build/$3.so" | tr -d ' ')" "$2"
    if [ $known = 1 ]; then echo "      now certifies: remove ${2##*.} from KNOWN_FAIL"; fail=1; fi
  elif [ $known = 1 ]; then
    printf '  %-40s KNOWN FAIL  %s\n' "$3" "$2"
  else
    printf '  %-40s FAILED  %s\n' "$3" "$2"; grep -m3 -iE "error|fail" <<<"$log" | sed 's/^/      /'; fail=1
  fi
}

echo "=== demo DSL entries and hand-written baselines ==="
V=LeanSVM.Verify
cert $V.VerifiedHandlerTest    $V.VerifiedHandlerTest.demoEntry            dsl_deposit
cert $V.VerifiedHandlerTest    $V.VerifiedHandlerTest.demoTransferEntry    dsl_transfer
cert $V.VerifiedCpiHandlerTest $V.VerifiedCpiHandlerTest.demoCloseEntry    dsl_close
cert Examples.DslHandBaseline  Examples.DslHandBaseline.depositEntry       hand_deposit
cert Examples.DslHandBaseline  Examples.DslHandBaseline.transferEntry      hand_transfer
cert Examples.DslHandBaseline  Examples.DslHandBaseline.closeEntry         hand_close

if [ "${1:-}" = "--all" ]; then
  echo "=== every Dsl*Test entry ==="
  for f in LeanSVM/Verify/Dsl*Test.lean; do
    mod=$(sed 's#/#.#g; s#\.lean$##' <<<"$f"); ns=$(awk '/^namespace /{print $2; exit}' "$f")
    lake build "$mod" >/dev/null
    for d in $(grep -oE '^def [A-Za-z0-9_]+Entry \(input : Ptr\)' "$f" | awk '{print $2}'); do
      cert "$mod" "$ns.$d" "all_${d}"
    done
  done
fi

echo "=== LiteSVM: DSL vs hand-written, row by row ==="
cargo test --quiet --manifest-path svm-runner/Cargo.toml --release --test dsl_entries -- --nocapture --test-threads=1 || fail=1
exit $fail
