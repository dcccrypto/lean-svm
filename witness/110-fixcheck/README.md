Witnesses for lean-svm#110 re-check at main 840b621 (Stage 1 336147f, 2A b3df974, 2B-1 1eb7dba, 2B-2 840b621).
Run from the repo root: `lake build LeanSVM.Compiler.StrictElfDischargeCursor` then `lake env lean witness/110-fixcheck/<file>.lean`.

- Stride.lean   : account-walk loop (`+ 10343`, `and -8`) makes `checkSpillProgFrame` false for every SpillProgCert; `noFullCertificate_of_loop`; `HasLoopB` is the computable test.
- Sibling.lean  : own-frame buffer initialised by a syscall/callee then read back is rejected when a sibling's spill range overlaps (same certs as `negative_uncertified_rejected`); own-store control accepted.
- Callee.lean   : `marshalCpiCalleeStateWith` states never satisfy `RuntimeInputContract` since `cpiBaselineNone`.
- Positives.lean: axioms of Toly's new positive witnesses.
- C4_LongBranchCertifyFails.lean: `--certify` path vs `relaxLongBranches` (unchanged at HEAD).
- Scan12.lean / Scan2.lean: `#eval` scans of the 12 compiled Percolator programs (need percolator-lean sources built against this lean-svm; not part of the lake build).
Old witness CertVacuity.lean (branch witness/cert-vacuity) no longer builds at HEAD: the certificate API changed.
