#!/usr/bin/env bash
# One A/B pair on one runner: cold `lake build` + certify phase for BASE and PATCHED.
# usage: pair.sh REP BASE_SHA PATCHED_SHA OUT_DIR
# Odd REP builds base first, even REP builds patched first (order swapped between repeats).
set -uo pipefail
rep=$1; base=$2; patched=$3; out=$4
root=$(pwd)
mkdir -p "$out"
tsv="$out/times.tsv"
echo -e "rep\tside\torder\tphase\twall_s\tuser_s\tsys_s\tmaxrss_kb\trc" > "$tsv"

timeit() { # side order phase cmd...
  local side=$1 order=$2 phase=$3; shift 3
  local tf; tf=$(mktemp)
  /usr/bin/time -f "%e\t%U\t%S\t%M" -o "$tf" "$@" >"$out/$side.$phase.log" 2>&1
  local rc=$?
  echo -e "$rep\t$side\t$order\t$phase\t$(tail -n1 "$tf")\t$rc" >> "$tsv"
  return $rc
}

certify_phase() { # side order dir
  local side=$1 order=$2 dir=$3
  cd "$dir"
  local bin=.lake/build/bin/lean-svm
  mkdir -p build
  local i=0
  while IFS='|' read -r mod entry flag; do
    i=$((i+1))
    local so="build/cert_$i.so"
    if [ "$flag" = "kernel-proof" ]; then
      timeit "$side" "$order" "certify_$i" lake env "$bin" certify "$mod" "$entry" --kernel-proof
    else
      timeit "$side" "$order" "certify_$i" lake env "$bin" build "$mod" "$entry" -o "$so" --certify
    fi
  done <<'LIST'
Examples.CompilerRegression|Examples.CompilerRegression.keccak256Entry|build
Examples.CompilerRegression|Examples.CompilerRegression.rentEntrypoint|build
Examples.PdaReturnData|Examples.PdaReturnData.entrypoint|build
LeanSVM.Verify.DslCheckedResultTest|LeanSVM.Verify.DslCheckedResultTest.depositEntry|build
LeanSVM.Verify.DslCheckedResultTest|LeanSVM.Verify.DslCheckedResultTest.cpiDepositEntry|build
LeanSVM.Verify.DslCheckedResultTest|LeanSVM.Verify.DslCheckedResultTest.closeEntry|build
LeanSVM.Svm.CertSyscallProg|LeanSVM.Svm.CertSyscallProg.returnDataEntry|kernel-proof
LeanSVM.Svm.CertSyscallProg|LeanSVM.Svm.CertSyscallProg.sha256Entry|kernel-proof
LIST
  sha256sum build/*.so > "$out/$side.elf.sha256" 2>/dev/null
  cd "$root"
}

run_side() { # side order sha
  local side=$1 order=$2 sha=$3
  local dir="$root/w-$side"
  rm -rf "$dir"
  git worktree add -q --detach "$dir" "$sha"
  echo "=== rep $rep: $side ($sha) cold build, position $order ==="
  (cd "$dir" && timeit "$side" "$order" lake_build lake build) || { echo "lake build failed for $side"; tail -n 30 "$out/$side.lake_build.log"; return 1; }
  # sync/drop caches not possible without root; sources are read from the same disk for both sides.
  certify_phase "$side" "$order" "$dir"
  df -h "$root" | tail -n1
  rm -rf "$dir/.lake"   # free disk before the second build
}

if [ $((rep % 2)) -eq 1 ]; then
  run_side base 1 "$base";    run_side patched 2 "$patched"
else
  run_side patched 1 "$patched"; run_side base 2 "$base"
fi

{
  echo "rep=$rep"
  echo "runner_os=$RUNNER_OS runner_arch=$RUNNER_ARCH runner_name=${RUNNER_NAME:-}"
  echo "image=${ImageOS:-}/${ImageVersion:-}"
  echo "nproc=$(nproc)"
  grep -m1 'model name' /proc/cpuinfo
  grep MemTotal /proc/meminfo
  lean --version 2>/dev/null
} > "$out/runner.txt"

if diff -q "$out/base.elf.sha256" "$out/patched.elf.sha256" >/dev/null; then
  echo "ELF identity: OK ($(wc -l < "$out/base.elf.sha256") files)" | tee "$out/elf_identity.txt"
else
  echo "ELF identity: DIFFER" | tee "$out/elf_identity.txt"; diff "$out/base.elf.sha256" "$out/patched.elf.sha256"
fi
