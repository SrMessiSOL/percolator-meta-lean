import DecisionGov.MetaWire
open DecisionGov.MetaWire

private def roundTrip (k : Layout) (fields : List Nat) : Bool := Id.run do
  let some bytes := serialize k fields | return false
  return bytes.size == size k && deserialize k bytes == some fields &&
    deserialize k (bytes.push 0) == some fields &&
    (deserialize k (bytes.extract 0 (bytes.size-1))).isNone &&
    (deserialize k (bytes.set! 0 0)).isNone

private def vote : List Nat := [1,2,3,4,5,6,7,2^120,9,255,120,20,100,0,0]
private def cfg := (serialize .vote vote).getD .empty
private def pool := "SUBPOOL1".toUTF8 ++ le 0 72 ++ le 900 8 ++ le 0 152 ++
  le 110 8 ++ le 10 8 ++ le 100 8 ++ le 20 8

#guard roundTrip .distribution [1,2,3,4,2^64-1,6,7,255]
#guard roundTrip .header [1,2,3,2^32-1,5,6,1]
#guard roundTrip .vote vote
#guard roundTrip .ballot [1,2,2^128-1,2^64-1,2^63]
#guard roundTrip .proposal [1,2,2^128-1,4,1,6,7]
#guard serialize .proposal [1,2,2^128,4,0,6,7] == none
#guard serialize .vote (vote.set 13 1 |>.set 14 1) == none
#guard deserialize .vote ((cfg.set! 257 1).set! 258 1) == none
#guard deserialize .vote (cfg.set! 257 2) == none
#guard word cfg 208 16 == some (2^120)
#guard word cfg 233 8 == some 120
#guard word cfg 249 8 == some 100
#guard entryOffset 10000 == 400104
#guard isSealed ((serialize .distribution [1,2,3,4,5,0,0,255]).getD .empty) == some false
#guard hasLiveBallot ((serialize .ballot [1,2,0,0,0]).getD .empty) == some true
#guard readBootstrapSchedule .empty == some (38880000,0)
#guard readBootstrapSchedule (le 0 16) == none
#guard readBootstrapSchedule (le 2 8 ++ le (2^64-1) 8) == none
#guard readBootstrapSchedule (le 20 8 ++ le 100 8) == some (20,100)
#guard readSubPoolOutstanding pool == some 900
#guard terminalRefundStartSlot pool cfg == some 130
#guard terminalRefundStartSlot (pool.set! 240 112) cfg == none
#guard terminalRefundStartSlot (pool.set! 248 0) cfg == none
#guard terminalRefundStartSlot (pool.set! 264 255) cfg == none
#guard terminalRefundStartSlot (pool.extract 0 271) cfg == none
#guard readSubPosition ("SUBPOS01".toUTF8 ++ le 1 32 ++ le 2 32 ++ le 42 25) (le 1 32) (le 2 32) == some 42
#guard takeU32 (le 42 5) == some (42,le 0 1)
#guard takeU64 (le 3 7) == none
#guard tokenBalance true 2 (le 1 32) (le 1 32) 42 == some 42
#guard !validateRecipientTokenDestination true 2 (le 1 32) (le 2 32) (le 1 32) (le 2 32)
#guard validateRecipientTokenDestination true 1 (le 1 32) (le 2 32) (le 1 32) (le 2 32)
