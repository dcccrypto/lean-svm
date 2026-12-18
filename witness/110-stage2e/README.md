# #110 Stage 2E-B follow-up (lean-svm 8657f48)

Run from the repo root at `8657f48`: `lake env lean witness/110-stage2e/StrideWalk.lean` (standard axioms only, log in `StrideWalk.log`).

- `checkSpillProgFrame_false_of_walk_syscall`: any `SpillProgCert` with `useAccWalk = true` fails on a program with a `.syscall` in its entry or in a reachable helper (`SpillReachability.lean:141`).
- `checkSpillProgFrame_false_of_loop` (re-proved at 8657f48 for `useAccWalk = false`) and `checkSpillProgFrame_false_of_loop_and_syscall` / `noFullCertificate_of_loop_and_syscall`: a program with the compiled `parseIxOnly` loop and a reachable syscall has no `FullReplayCertificate` / `FullCursorReplayCertificate`. Instance: `parseIxLoopSys_no_fullCertificates`.
- `realLoop_walkCert_rejected_but_sub64_accepted` (`decide +kernel`): the down-counting walk certificate for the verbatim EvilMatcher loop is rejected; the same program with `add64 v6, -1` replaced by `sub64 v6, 1` is accepted. `addNeg1_accIdx_unknown`: `add64 (.accIdx true false true) (-1) = .unknown` (`SpillTransfer.lean:399` only steps on `sub64 _, 1`).

`Scan.lean` / `Scan2.lean` compile the 12 Percolator programs (percolator-lean `26ea7ea` sources, built against this commit; they import `StrideWalk` as a module) and report, per program, reachable syscalls and the account-walk shape (`Scan.log`, `Scan2.log`).
- `NoFixpoint.lean`: `no_fixpoint_inputPtr_stride` re-proved at `8657f48` (pre-2E domain: `inputPtr + range` has no loop-header fixed point).
