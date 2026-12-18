# #110 Stage 2G follow-up (lean-svm bb9bfe3)

From the repo root at `bb9bfe3`, run `lake env lean witness/110-stage2g/Walk2G.lean`. It uses standard axioms only; the log is in `Walk2G.log`.

- `checkSpillProgFrame_false_of_helper_loop`: if a reachable helper contains the verbatim compiled account-walk loop (EvilMatcher `fn_0_`: `add64 v6, -1`, stride `(len + 10343) & -8`), `checkSpillProgFrame` is false for every `SpillProgCert`, with either `useAccWalk` value. The cause: `computeWalkCleanBlocks` returns `[]` for `u != 0` (`SpillReachability.lean:211`).
- `helper_blocks_walkFree`: with `useAccWalk = true`, an accepted certificate gives every reachable helper block a walk-free entry environment.
- `noFullCertificate_of_helper_loop` and the instance `helperLoopProg_no_fullCertificates`: the entry calls the loop as helper `parseIxOnly` (EvilMatcher shape), and no `FullReplayCertificate` / `FullCursorReplayCertificate` exists. Reachability is derived from `checkFrameLayout`.
- `realLoop_entry_walkCert_accepted_2G` (`decide +kernel`) is the control: the same loop with the natural down-counting walk certificate is accepted in the entry, so 2G does close the `add64 -1` step for entry loops.

`Scan3.lean` compiles the 12 Percolator programs (percolator-lean `b46e2f8` sources, built against this commit; it imports `Walk2G` as a module). For each program it reports reachable syscalls, where the stride function sits, `HasLoopB`, and the step-helper call loops (`Scan3.log`).
