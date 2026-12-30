@[inline] def isKey (k : Pubkey) : Bool := !(k == Pubkey.zero)

Scalar.require (s.fee == 0 || isKey s.reward) 2
Scalar.require (isKey s.rest || isKey s.reward) 3
