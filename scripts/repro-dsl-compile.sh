#!/bin/bash
# Repro: no VerifiedHandler-DSL entry compiles with `lean-svm build`; the same handler written on raw Query does.
cd "$(dirname "$0")/.."
lake build LeanSVM.Verify.VerifiedHandlerTest LeanSVM.Verify.VerifiedCpiHandlerTest Examples.DslProbe >/dev/null || exit 1
mkdir -p build
try() { printf '%-62s ' "$2"; lake exe lean-svm build "$1" "$2" -o "build/$3.so" 2>&1 | grep -E "compile error|ELF .so size" | sed 's/^ *//' | head -1; }
try LeanSVM.Verify.VerifiedHandlerTest    LeanSVM.Verify.VerifiedHandlerTest.demoEntry          dsl_demoEntry
try LeanSVM.Verify.VerifiedCpiHandlerTest LeanSVM.Verify.VerifiedCpiHandlerTest.demoCloseEntry  dsl_demoCloseEntry
try Examples.DslProbe Examples.DslProbe.entryV1 v1_dsl_run_matchslot
try Examples.DslProbe Examples.DslProbe.entryV3 v3_accountspec_check_only
try Examples.DslProbe Examples.DslProbe.entryV4 v4_inline_reducible_specs
try Examples.DslProbe Examples.DslProbe.entryV5 v5_inline_specs_entryNoClock
try Examples.DslProbe Examples.DslProbe.entryV6 v6_inline_specs_if_slot
try Examples.DslProbe Examples.DslProbe.entryV2 v2_query_close_no_guards
try Examples.DslProbe Examples.DslProbe.entryV7 v7_query_close_hand_guards
