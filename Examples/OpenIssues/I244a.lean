import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Compiler.CertifyDriver
namespace Demo
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslBoundCpiExt
accounts Pay := state, other, program

open Pay LeanSVM.Verify.Query in
@[inline] def readIt : Query (Fin 3) 9 (UInt64 × UInt8) := do
  let k ← byte state 40
  let v ← branch (k == 0) (word other 48) (word other 56)
  check (v > 0) 5
  return (v, k)

open Pay in
@[inline] def call : BoundCpiSpecExt (Fin 3) (UInt64 × UInt8) UInt64 :=
  .unsigned (.field state 8) program 184 72 (fun a _ _ => .u8 1 <| .u64 a.1 .nil)
    (fun _ _ _ => .cons state true false <| .cons other true false .nil) 7

open Pay in
@[inline] def pay : VerifiedCpiHandler2 (Fin 3) 9 (UInt64 × UInt8) UInt64 where
  first := state
  second := other
  specs := [(state, { writable := true, owner := .program, minSize := 64 }),
    (other, { writable := true, owner := .program, minSize := 64 })]
  distinct := [(state, other)]
  read := readIt
  compute := fun a _ => LeanSVM.Verify.Query.Scalar.add a.1 1
  fields₁ := fun _ _ b => .put 0 b .nil
  fields₂ := fun _ _ b => .put 0 b .nil
  after := fun a slot b p => call.toAfter a slot b p

def handle (input : Ptr) : SolanaM Unit :=
  unroll_entry [call, BoundCpiSpecExt.toAfter, BoundCpiSpecExt.unsigned, invokeBoundExt, requireProgTarget,
    keyPtrExt, IxBytes.u8, IxBytes.u64, IxBytes.nil, BoundEntries.cons, BoundEntries.nil, PdaSpecN.withOpt]
    (pay.entry getClockSlot 3 input)
end Demo
