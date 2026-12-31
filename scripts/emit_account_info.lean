/-
  A hand-written program for `svm-runner/tests/model_gaps.rs` (lean-svm#267), which the compiler refuses to produce:
  it calls with its account info on the stack (`stack`) or at the start of its account's data (`data`), and says
  that there is one info or none.
  `lake env lean --run scripts/emit_account_info.lean stack|data 0|1 <out.so>`

  Accounts: the program's account with 64 bytes of data, and the program to call.
-/
import LeanSVM.SBPF.ELF

open LeanSVM.SBPF

/-- Writes `value` to `[base + off]`, computing it as `from + add`. -/
def put (base : Reg) (off : Int16) (src : Reg) (add : Int32) : List Insn :=
  [.alu64Reg .mov .r3 src, .alu64Imm .add .r3 add, .stx .b8 base .r3 off]

def program (inData : Bool) (count : Int32) : List Insn :=
  -- r6: the input. r7: the metas, the instruction at r7 + 64. r8: the account info.
  [.alu64Reg .mov .r6 .r1, .alu64Reg .mov .r7 .r10, .alu64Imm .add .r7 (-512),
   .alu64Reg .mov .r8 (if inData then .r6 else .r7), .alu64Imm .add .r8 (if inData then 96 else 128)]
  -- one meta: the account, writable, not a signer
  ++ put .r7 0 .r6 16 ++ [.stImm .b8 .r7 8 1]
  -- the info: key, lamports, data length, data, owner, rent epoch, flags
  ++ put .r8 0 .r6 16 ++ put .r8 8 .r6 80 ++ [.stImm .b8 .r8 16 64] ++ put .r8 24 .r6 96 ++ put .r8 32 .r6 48
  ++ [.stImm .b8 .r8 40 0, .stImm .b8 .r8 48 0x100]
  -- the instruction: the second account's key, the meta, no data
  ++ put .r7 64 .r6 10416 ++ put .r7 72 .r7 0
  ++ [.stImm .b8 .r7 80 1, .stImm .b8 .r7 88 0, .stImm .b8 .r7 96 0]
  ++ [.alu64Reg .mov .r1 .r7, .alu64Imm .add .r1 64, .alu64Reg .mov .r2 .r8, .alu64Imm .mov .r3 count,
      .alu64Imm .mov .r4 0, .alu64Imm .mov .r5 0, .callSyscall "sol_invoke_signed_c",
      .alu64Imm .mov .r0 0, .exit]

def main (args : List String) : IO UInt32 := do
  match args with
  | [where_, count, out] =>
    unless (where_ == "stack" || where_ == "data") && (count == "0" || count == "1") do return 2
    match emitElf (program (where_ == "data") (if count == "0" then 0 else 1)).toArray ByteArray.empty with
    | .ok (elf, _) =>
      IO.FS.writeBinFile out elf
      return 0
    | .error e =>
      IO.eprintln e
      return 1
  | _ => return 2
