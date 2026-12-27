import DecisionGov.Receipt

set_option autoImplicit false

namespace DecisionGov.ReceiptTests
open Receipt

-- Raw quote units and locked shares from scripts/insurance_bank.py.
private def amount := 100_000_000
private def shares := 99_999_000
private def funded : State :=
  { cash := amount, total := amount, held := shares, minShares := shares, lastDeposit := 10_000 }

#guard (deposit {} 10_000 amount (shares + 1)).isNone
#guard deposit {} 10_000 amount shares == some funded
#guard (withdraw funded 10_000 shares (shares + 1)).isNone
#guard withdraw funded 10_000 shares shares ==
  some ⟨99_999_000, { cash := 1_000, total := 1_000, lastDeposit := 10_000 }⟩

private def loss : State := { funded with cash := 75_000_000, cooldown := 5 }
#guard (withdraw { funded with cooldown := 5 } 10_004 shares 1).isNone
#guard (withdraw loss 10_005 shares 74_999_251).isNone
#guard withdraw loss 10_005 shares 74_999_250 ==
  some ⟨74_999_250, { cash := 750, total := 1_000, cooldown := 5, lastDeposit := 10_000 }⟩

private def delayed : State := { funded with delay := 20 }
private def pending : State :=
  { delayed with requested := shares, unlockSlot := 10_020, limit := shares }
private def topped : State := { pending with cash := 110_000_000 }
#guard (withdraw delayed 10_020 shares 1).isNone
#guard request delayed 10_000 shares == some pending
#guard (request pending 10_001 1).isNone
#guard (withdraw topped 10_019 shares shares).isNone
#guard part topped shares == 109_998_900
#guard (withdraw topped 10_020 shares (shares + 1)).isNone
#guard withdraw topped 10_020 shares shares ==
  some ⟨99_999_000, { cash := 10_001_000, total := 1_000, delay := 20, lastDeposit := 10_000 }⟩

-- Additional scalar cases for issuance, timing, fronted funds and partial exits.
#guard (deposit {} 0 locked 0).isNone
#guard (deposit { cash := 17 } 0 1_010 10).map State.total == some 1_027
#guard (deposit loss 10_010 100 133).map State.held == some (shares + 133)
#guard (deposit loss 10_010 100 134).isNone
#guard (deposit { funded with cash := 99_999 } 0 100 0).isNone
#guard (deposit { funded with cash := 100_000 } 0 100 0).isSome
#guard (deposit { cash := maxWord } 0 1_001 1).isNone
#guard (withdraw funded 10_000 1 0).isNone
#guard (withdraw { funded with cooldown := 5 } 10_005 1 1).isSome
#guard (request delayed (maxWord - 19) 1).isNone
#guard (request delayed (maxWord - 20) 1).map State.unlockSlot == some maxWord
#guard (withdraw { pending with requested := 9 } 10_020 10 1).isNone
#guard withdraw { pending with cash := 75_000_000 } 10_020 10 7 ==
  some ⟨7, { pending with
    cash := 74_999_993, total := amount - 10, held := shares - 10, minShares := shares - 10,
    requested := shares - 10, limit := shares - 10 }⟩

private def lent : State := { delayed with cash := 75_000_000, fronted := 25_000_000 }
#guard (deposit lent 10_000 100 0).isNone
#guard (request lent 10_000 shares).map State.limit == some shares
#guard (request { lent with buffer := true } 10_000 shares).map State.limit == some 74_999_250
#guard money { lent with cash := maxWord } == maxWord
#guard ((request lent 10_000 shares).bind fun s => withdraw s 10_020 shares 1).map Exit.payout ==
  some 74_999_250

-- A worthless receipt can only be surrendered explicitly. No quote is paid.
private def wiped : State := { pending with cash := 0 }
#guard (request { delayed with cash := 0 } 10_000 shares).isNone
#guard (withdraw wiped 10_020 shares 1).isNone
#guard (deposit wiped 10_020 100 0).isNone
#guard forfeit wiped true == some { total := locked, lastDeposit := 10_000, delay := 20 }
#guard (forfeit { wiped with fronted := 2 } true).isNone
#guard (forfeit { wiped with cash := 1 } true).isSome
#guard (forfeit funded true).isNone
#guard (forfeit funded false).isSome

end DecisionGov.ReceiptTests
