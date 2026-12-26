# what the changed programs do; no failure stops the listing
mkdir -p out
one() { local m=$1 n=$2 d=$1.$2; lake env .lake/build/bin/lean-svm build $m $d -o out/$n.so --dump-ir > out/$n.ir 2>&1
  if lake env .lake/build/bin/lean-svm build $m $d -o out/$n.c.so --certify > out/$n.cert 2>&1; then echo "PASS $n"; else echo "REFUSED $n $(grep -m1 -i 'failed\|error' out/$n.cert | tail -c 200)"; fi; }
export -f one
{ sed 's/^/LeanSVM.Verify.NarrowDivTest /' ci/entries.txt; for e in pairsEntry loopsEntry searchEntry; do echo LeanSVM.Verify.MeaningLoopTest $e; done; for e in entry narrowDivEntry; do echo LeanSVM.Verify.MeaningArithTest $e; done; } |
  xargs -P4 -L1 bash -c 'one $0 $1' | sort | tee out/summary.txt
