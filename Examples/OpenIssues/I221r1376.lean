import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.TypedRecord
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TransactionHandlerCall

set_option autoImplicit false

namespace Repro
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord LeanSVM.Verify.Handler

accounts Withdraw := position, owner, authority, payee, core

svm_struct Position marker "POSN" where
  | owed : u64
  | owner : pubkey

svm_record_theorems Position

def coreProgram : Pubkey := ⟨99, 0, 0, 0⟩

def authority : PdaCheck (Fin Withdraw.count) where
  tag     := 0x68747561
  account := Withdraw.authority

def payOut : BoundCpiSpecExt (Fin Withdraw.count) UInt64 Unit :=
  { BoundCpiSpecExt.unsigned (.const coreProgram) Withdraw.core 1376 16
      (fun owed _ _ => IxBytes.u8 1 (IxBytes.u64 owed IxBytes.nil))
      (fun _ _ _ => BoundEntries.cons Withdraw.authority false true
        (BoundEntries.cons Withdraw.payee true false BoundEntries.nil))
    with passed := some 8 }

@[inline] def withdraw (_now : UInt64) : VerifiedHandlerN 1 (Fin Withdraw.count) 0 UInt64 Unit where
  targets := fun _ => Withdraw.position
  specs := [(Withdraw.position, Position.account { writable := true }),
    (Withdraw.owner, { signer := true, writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check (← same (Position.q.owner Withdraw.position) (.account Withdraw.owner)) Err.illegalOwner
    Position.q.owed Withdraw.position
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Position.set [.owed 0]
  event := fun owed _ _ => ⟨1, owed, 0, 0, 0⟩

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry authority.gate withdraw 0 Withdraw.owner payOut (input := input))

end Repro
