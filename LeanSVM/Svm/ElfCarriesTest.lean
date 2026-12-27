import LeanSVM.Runtime
import LeanSVM.Verify.WitnessAuto

/-!
# A call whose account infos lie where a called program can write is refused (`lean-svm#267`)

The program P calls Q with account A read-only and account B writable, and puts its array of account infos inside B's
data, where Q can write. Q would overwrite the length in A's info, and the call would hand A back 20000 bytes long,
which nothing checks for a read-only account: the model would accept an account that grew by more than 10240 bytes.
The model refuses the call, as Solana does.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.ElfCarriesTest

open LeanSVM LeanSVM.Verify LeanSVM.Svm

private def P : Pubkey := ⟨1, 0, 0, 0⟩
private def Q : Pubkey := ⟨2, 0, 0, 0⟩
private def ka : Pubkey := ⟨3, 0, 0, 0⟩
private def kb : Pubkey := ⟨4, 0, 0, 0⟩
private def chain : Chain := WitnessAuto.mkChain 0
  [{ key := ka, owner := P, lamports := 1000000, data := ByteArray.empty },
   { key := kb, owner := Q, lamports := 1000000, data := ByteArray.mk (Array.replicate 200 0) }]
private def metas : List TxAccMeta := [{ key := ka, isWritable := true }, { key := kb, isWritable := true }]

private def put (mem : UInt64 → UInt8) (p v : UInt64) : UInt64 → UInt8 :=
  fun a => if a - p < 8 then ((v >>> ((a - p) * 8)) &&& 0xff).toUInt8 else mem a

/-- Whether the call is refused. -/
def refused : Bool :=
  let specs := txAccSpecs chain metas []
  let a := accPtr ACC_MEM_LO specs 0
  let b := accPtr ACC_MEM_LO specs 1
  let infos := b + 88
  let ix : UInt64 := 0x200000000
  let am := ix + 64
  let prog := ix + 128
  let start := serializeTx chain metas [] ByteArray.empty P
  let m := start.mem
  -- the instruction for Q: B writable, A read-only
  let m := put (put (put (put (put m ix prog) (ix + 8) am) (ix + 16) 2) (ix + 24) 0) (ix + 32) 0
  let m := put m prog 2
  let m := put (put (put (put m am (b + 8)) (am + 8) 1) (am + 16) (a + 8)) (am + 24) 0
  -- two account infos, inside B's data
  let info := fun (m : UInt64 → UInt8) (at_ slot : UInt64) (len flags : UInt64) =>
    put (put (put (put (put (put (put m at_ (slot + 8)) (at_ + 8) (slot + 72)) (at_ + 16) len)
      (at_ + 24) (slot + 88)) (at_ + 32) (slot + 40)) (at_ + 40) 0) (at_ + 48) flags
  let m := info m infos a 0 0
  let m := info m (infos + 56) b 200 0x100
  let callee : VerifyCpiHandler := fun mem _ => (0, put mem (infos + 16) 20000)
  match sysInvokeSignedC ix infos 2 0 0 { start with mem := m, cpiHandler := callee } with
  | .err _ _ => true
  | .ok _ _ => false

#guard refused

end LeanSVM.Svm.ElfCarriesTest
