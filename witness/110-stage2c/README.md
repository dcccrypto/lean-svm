Witnesses against aeyakovenko/lean-svm main 31d837a (Stage 2C).
Run from a lean-svm checkout at 31d837a: `lake env lean witness/110-stage2c/Stride.lean` (and NoFixpoint.lean).
- Stride.lean: `checkSpillProgFrame_false_of_loop`, `noFullCertificate_of_loop`, `parseIxLoop_no_fullCertificates`.
  The verbatim account-walk loop (parseIxOnly blocks of EvilMatcher fn_0_) has no `FullReplayCertificate`/`FullCursorReplayCertificate`
  at 31d837a. Adapted from witness/110-fixcheck/Stride.lean (only the branch-refinement step of `checkSpillTerm` changed).
- NoFixpoint.lean: `no_fixpoint_inputPtr_stride`: cursor + stride (range [0,H], H>0) is never `le` the cursor, so no loop-header
  environment is a fixed point under the Stage 2C `.add64 (.inputPtr,.range)` transfer.
- Scan12.lean: HasLoopB scan of the 12 Percolator entrypoints (needs the percolator-lean sources; see RESULT).
All print standard axioms only.
