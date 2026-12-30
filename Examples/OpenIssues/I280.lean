import LeanSVM.SBPF.RequisiteVerifier
open LeanSVM.SBPF

def bytesOf (l : List UInt8) : ByteArray := ByteArray.mk l.toArray

/-- #280: lddw whose second slot has dst = 1. solana-sbpf 0.23.0 accepts it. -/
def lddwDst : ByteArray := bytesOf
  [0x18, 0, 0, 0, 0x44, 0x33, 0x22, 0x11,
   0x00, 0x01, 0, 0, 0x88, 0x77, 0x66, 0x55,
   0x95, 0, 0, 0, 0, 0, 0, 0]

/-- #262 item 2 / PR 284: `jeq r10, 0, +0; exit`. solana-sbpf refuses it (CannotWriteR10). -/
def jeqR10 : ByteArray := bytesOf
  [0x15, 0x0a, 0, 0, 0, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0]

def verdict (b : ByteArray) : String :=
  match verifyProgram b with
  | .ok () => "ACCEPTED"
  | .error _ => "REFUSED"

#eval IO.println s!"MARK280 lddw-second-slot-dst {verdict lddwDst}"
#eval IO.println s!"MARK262 jeq-r10 {verdict jeqR10}"
