#!/usr/bin/env bash
# One group of open-issue checks. Every case prints its exit code; a refusal does not fail the job.
set -u
group=$1
mkdir -p build
svm() { lake env .lake/build/bin/lean-svm "$@"; }
t() { # label command...
  local label=$1; shift
  echo "::group::$label"
  local start=$SECONDS
  timeout 1500 "$@" >"build/out.log" 2>&1; local rc=$?
  tail -n 60 build/out.log
  echo "::endgroup::"
  echo "RESULT $label exit=$rc secs=$((SECONDS-start))"
  grep -hE "MARK|error|certification failed|kernel-proof|STRICT|CERTIFIED|REFUSED|violation|OK\]|test result|panicked|^test |different versions|values differ|certified|ERROR" build/out.log | head -n 14 | sed "s/^/OUT $label| /"
}
lb() { t "$1" lake build "$2"; }
cert() { # label module decl
  t "$1" svm build "$2" "$3" -o "build/$1.so" --certify
}
kp() { t "$1" svm certify "$2" "$3" --kernel-proof; }
OI=Examples.OpenIssues
t base lake build lean-svm
case $group in
pinned)
  lb i180-209-267-modelgaps Examples.ModelGaps
  lb i244b-diagtest LeanSVM.Verify.DslCertifyDiagTest
  lb i265-readbounds Examples.TwoAccountReadBounds
  lb i280-262 $OI.I280
  lb i223-hygiene $OI.I223
  lb i237-grow $OI.I237
  lb i198-clock $OI.I198
  lb i228-build LeanSVM
  t i228-joinorder lake env lean Examples/OpenIssues/I228.lean
  lb i266-build Examples.HelperWalkReplay
  d=Examples.HelperWalkReplay.callerBoxSlotsShapeEntrypoint
  cert i266-certify Examples.HelperWalkReplay $d
  t i266-checkspill svm certify Examples.HelperWalkReplay $d --check-spill build/i266-certify.so
  ;;
certA)
  lb b-218 $OI.I218; cert i218 $OI.I218 R2.entry
  for r in 776 1024 1376; do lb b-221r$r $OI.I221r$r; cert i221r$r $OI.I221r$r Repro.entry; done
  lb b-225 $OI.I225; cert i225 $OI.I225 CeilProbe.out
  lb b-229 $OI.I229; cert i229 $OI.I229 N3.entrypoint
  lb b-244a $OI.I244a; cert i244a $OI.I244a Demo.handle
  lb b-244c $OI.I244c; cert i244c $OI.I244c M1.go
  lb b-258 $OI.I258; cert i258 $OI.I258 OI258.entry
  lb b-263 $OI.I263; cert i263div $OI.I263 OI263.divEntry; cert i263widen $OI.I263 OI263.widenEntry
  lb b-260 Examples.Issue60Regression
  for e in entryFee entryUnit entryErrorPayload; do cert i260-$e Examples.Issue60Regression Examples.Issue60Regression.$e; done
  python3 ci-open/i226.py
  lb b-226 LeanSVM.Verify.OfferCallTest; cert i226 LeanSVM.Verify.OfferCallTest LeanSVM.Verify.OfferCall.Test.entry
  ;;
certB)
  lb b-285 $OI.I285
  cert i285-two $OI.I285 Repro.twoEntry
  kp i285-two-kernel $OI.I285 Repro.twoEntry
  kp i285-four-kernel $OI.I285 Repro.fourEntry
  lb b-275 LeanSVM.Svm.CertSyscallProg
  kp i275-log64 LeanSVM.Svm.CertSyscallProg LeanSVM.Svm.CertSyscallProg.log64Entry
  kp i275-sha256 LeanSVM.Svm.CertSyscallProg LeanSVM.Svm.CertSyscallProg.sha256Entry
  lb b-283 LeanSVM.Compiler.CertKernel
  t i283-flagjoin lake env lean Examples/FlagJoin.lean
  git apply ci-open/i285.patch && echo "RESULT i285-patch-applies exit=0"
  lake build lean-svm >/dev/null 2>&1; echo "RESULT i285-patched-build exit=$?"
  kp i285-patched-two-kernel $OI.I285 Repro.twoEntry
  ;;
chain)
  lb b-276 LeanSVM
  lb b-276ex Examples.BurnTally
  lb b-276calls Examples.CallsVerify
  t i276-model lake env lean --run Examples/CallsVerifyModel.lean
  lb b-281 Examples.SystemTransferZero
  lb b-273 Examples.StrayLoads
  for x in calls_verify system_transfer_zero stray_loads; do
    t chain-$x cargo test --manifest-path svm-runner/Cargo.toml --release --test $x -- --nocapture --test-threads=1
  done
  ;;
esac
