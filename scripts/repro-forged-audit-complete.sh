#!/usr/bin/env bash
# Repro: LeanSVM.Svm.Checker + hygiene accept an audit_complete the kernel never checked.
set -uo pipefail
lake build LeanSVM.Svm.ForgeDemoCheck 2>&1 | grep -E "FORGE|AUDIT_SURFACE|Hygiene & Axiom Audit PASSED\] [0-9]+ theorems under .LeanSVM.Svm.ForgeDemo|error|Build completed"
echo "build rc=${PIPESTATUS[0]} (0 = checker + hygiene accepted; boom : False depends on std axioms only)"
lake env leanchecker LeanSVM.Svm.ForgeDemo.Proofs; echo "leanchecker rc=$? (1 = kernel replay rejects it)"
