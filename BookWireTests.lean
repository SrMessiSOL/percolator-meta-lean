import DecisionGov.BookWire
open DecisionGov.BookWire

#guard slotOff 31 + 178 == 5996
#guard gcdU64 8 12 == some 4
#guard gcdU64 0 3 == none
#guard asU64 (2^64) == none
#guard asU64 (2^64-1) == some (2^64-1)
#guard bookRdU64 (DecisionGov.MetaWire.le 1 8) 1 == none
#guard bookRdU128 (DecisionGov.MetaWire.le 1 16) 1 == none
#guard (bookRdKey (DecisionGov.MetaWire.le 1 32) 1).isNone
#guard (bookWrU128 (DecisionGov.MetaWire.le 0 16) 0 (2^128)).isNone
#guard (bookWrU128 (DecisionGov.MetaWire.le 0 16) 1 7).isNone
#guard ((bookWrU128 (DecisionGov.MetaWire.le 55 20) 4 (2^128-1)).bind
  (fun d => bookRdU128 d 4)) == some (2^128-1)
