Witnesses for aeyakovenko/lean-svm#110 Stage 2D (main 1efcae0). Each file: `lake env lean witness/110-stage2d/X.lean` from a lean-svm checkout at 1efcae0.
- HostPriv.lean: `syscallInit_hostSafe_field_false` - for Toly's own syscallInitProg, HostSafePriv (hostSafe field) is false (std axioms).
- Sibling.lean, NewGaps.lean, NewGaps2.lean: item-1 syscall/callee probes (accepted/rejected as annotated).
- Stride.lean, NoFixpoint.lean, Scan12.lean: account-walk stride (still open at 1efcae0; not claimed closed).
- Callee.lean: cpiBaselineNone scope note (unchanged).
- Scan3/Scan4 (+classify_scan3.py): real-ELF scans; need the 12 Percolator sources compiled against 1efcae0 (percolator-lean d05d826 sources).
