import LeanSVM
open LeanSVM

def CeilProbe.out (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (do
    let a ← loadU64 input 8
    let b ← loadU64 input 16
    let r ← LeanSVM.Math.mulDiv64Ceil a b 1000000
    SolanaM.require (r <= 5) 1) s
