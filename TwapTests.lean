import DecisionGov.Twap

/-!
Raw-unit examples from twap/tests/twap.rs at d1a147cc, plus checked-width,
slot and rounding boundaries. Numeric bidder IDs stand in for public keys.
-/
set_option autoImplicit false
namespace DecisionGov.TwapTests
open Twap

#guard defaultMarket0Pair == ⟨"BTC", "USDC"⟩
#guard defaultMarketRiskConfig == ⟨20, 500, 20⟩
#guard defaultPermissionlessMarketCreationFeeUsdcAtoms == 1_000_000_000
#guard defaultGenesisPeriodSlots == 15_552_000
#guard floorLog2 0 == 0 && floorLog2 1 == 0 && floorLog2 7 == 2 && floorLog2 8 == 3
#guard floorLog2 18_446_744_073_709_551_615 == 63
#guard logTimeWeight 8 7 == some 21
#guard logTimeWeight 1 maxAmount == some 0
#guard (logTimeWeight 4 maxAmount).isNone
#guard mulDivFloor 7 9 4 == some 15
#guard (mulDivFloor 0 1 0).isNone
#guard (mulDivFloor maxAmount 2 2).isNone
#guard mulDivFloor maxAmount 1 maxAmount == some 1

-- twap.rs:122–177. A snapshot's split differs from spendable profit.
private def atHandoff : Market0Insurance := ⟨200, 0, 200, 8_000⟩
private def profitable : Market0Insurance := ⟨600, 0, 280, 8_000⟩
#guard Market0Insurance.new 200 0 == some atHandoff
#guard atHandoff.snapshot.surplus == 200
#guard atHandoff.snapshot.buyBurnBudget == some 160
#guard atHandoff.snapshot.retainedSurplus == some 40
#guard atHandoff.withdrawableSurplus == some 0
#guard (Schedule.market0Default 10_000 atHandoff).map Schedule.totalBudget == some 0
#guard atHandoff.recordProfit 400 == some profitable
#guard profitable.withdrawableSurplus == some 320
#guard profitable.expectedFloor == some 280
private def standard : Schedule := ⟨10_000, 100_000, 320, 600, 150, 8_000⟩
#guard Schedule.market0Default 10_000 profitable == some standard
#guard standard.budgetReleasedBy 10_000 == some 0
#guard standard.budgetReleasedBy 10_599 == some 0
#guard standard.budgetReleasedBy 10_600 == some 2
#guard standard.budgetReleasedBy 99_400 == some 317
#guard standard.budgetReleasedBy 100_000 == some 320
#guard (Schedule.newInterval 0 1 151 profitable).isNone
#guard (Schedule.newInterval 0 0 1 profitable).isNone
#guard (Schedule.newInterval maxSlot 1 1 profitable).isNone
#guard (Schedule.newInterval 0 maxSlot 2 profitable).isNone
#guard (Schedule.new 7 7 profitable).isNone
#guard (Schedule.new 7 6 profitable).isNone
#guard (Schedule.new 7 157 profitable).isSome
#guard (Schedule.new 7 158 profitable).isNone

-- twap.rs:73–120. Reuse the first call's actual bids and insurance.
private def schedule : Schedule := ⟨100, 200, 320, 50, 2, 8_000⟩
private def bids : List Bid := [⟨1, 300, 100, 0, 0⟩, ⟨2, 200, 200, 0, 0⟩, ⟨3, 50, 50, 0, 0⟩]
private def first := (State.new schedule).execute profitable bids 150
private def second := first.bind fun e => e.next.execute e.insurance e.plan.bids 200
#guard Schedule.newInterval 100 50 2 profitable == some schedule
#guard (State.new schedule).nextReleasableBudgetBy 200 == some 160
#guard first.map (fun e => (e.next.pulled, e.next.burned, e.insurance.balance)) == some (160, 360, 440)
#guard first.map (fun e => e.plan.fills) == some [⟨1, 100, 300⟩, ⟨2, 60, 60⟩]
#guard second.map (fun e => (e.next.pulled, e.next.burned, e.insurance.balance)) == some (320, 520, 280)
#guard second.map (fun e => e.plan.fills) == some [⟨2, 140, 140⟩, ⟨3, 20, 20⟩]
#guard second.map (fun e => e.plan.bids.map Bid.remainingUsdc) == some [some 0, some 0, some 30]
#guard (second.bind fun e => e.insurance.withdrawableSurplus) == some 0

-- twap.rs:178–210,288–307. A loss consumes spendable growth before impairing the floor.
private def impaired : Market0Insurance := ⟨470, 0, 480, 8_000⟩
private def filled : Market0Insurance := ⟨480, 0, 480, 8_000⟩
private def restored : Market0Insurance := ⟨580, 0, 500, 8_000⟩
private def one := State.new ⟨100, 200, 320, 100, 1, 8_000⟩
private def parity : List Bid := [⟨1, 500, 500, 0, 0⟩]
#guard ((Market0Insurance.new 400 0).bind (·.recordProfit 400) |>.bind (·.recordLoss 330)) == some impaired
#guard one.executableBudget impaired parity 200 == some 0
#guard impaired.recordProfit 10 == some filled
#guard filled.withdrawableSurplus == some 0
#guard filled.recordProfit 100 == some restored
#guard one.executableBudget restored parity 200 == some 80
#guard (one.execute restored parity 200).map (fun e => e.insurance.balance) == some 500
private def governed := (Market0Insurance.new 100 0 9_000).bind (·.recordProfit 100)
#guard governed == some ⟨200, 0, 110, 9_000⟩
#guard (governed.bind fun s => Schedule.new 0 1 s).isNone
#guard (governed.bind fun s => Schedule.new 0 1 s 9_000).isSome
#guard (governed.bind (·.recordLoss 95) |>.bind (·.recordProfit 100)) == some ⟨205, 0, 120, 9_000⟩
#guard (profitable.setSurplusBuyBurnBps 10_001).isNone
#guard (profitable.recordProfit 0).isNone
#guard (profitable.recordLoss 0).isNone
#guard (profitable.recordLoss 601).isNone
#guard (profitable.pullSurplus 321).isNone
#guard (profitable.pullSurplus 320).map Market0Insurance.balance == some 280
#guard ((Market0Insurance.new 1 100).bind (·.recordProfit 100)) == some ⟨101, 100, 1, 8_000⟩
#guard ((Market0Insurance.new 1 0).bind (·.recordProfit maxAmount)).isNone
#guard ((Market0Insurance.new 0 0).bind (·.recordProfit maxAmount)).isNone
#guard (Market0Insurance.expectedFloor ⟨0, 1, maxAmount, 0⟩).isNone

-- twap.rs:309–399,809–865. Partial fills round down, sub-atom fills wait.
private def tiny := State.new ⟨0, 1, 1, 1, 1, 8_000⟩
private def pool : Market0Insurance := ⟨2, 0, 1, 8_000⟩
private def bid : Bid := ⟨1, 3, 2, 0, 0⟩
private def dust : Bid := ⟨2, 1, 100, 0, 0⟩
private def huge : Bid := ⟨3, maxAmount, maxAmount, 0, 0⟩
private def over : Bid := ⟨4, 10, 10, 11, 0⟩
#guard Bid.new 1 3 2 == some bid
#guard (Bid.new 0 3 2).isNone
#guard (Bid.new 1 maxAmount maxAmount).isNone
#guard (tiny.execute pool [bid] 1).map (fun e => e.plan.bids) == some [⟨1, 3, 2, 1, 1⟩]
#guard (tiny.execute pool [dust] 1) == some ⟨tiny, pool, { bids := [dust] }⟩
#guard (tiny.execute pool [huge] 1) == some ⟨tiny, pool, { bids := [huge] }⟩
#guard tiny.executableBudget pool [] 1 == some 0
#guard (tiny.execute pool [huge, over, ⟨5, 2, 1, 0, 0⟩] 1).map (fun e => e.plan.fills) ==
  some [⟨5, 1, 2⟩]
#guard (tiny.execute pool (List.replicate 65 bid) 1).isNone
#guard (tiny.execute pool (List.replicate 64 bid) 1).isSome
#guard (tiny.execute pool (List.replicate 65 bid) 0).isSome
#guard (State.execute { tiny with burned := maxAmount } pool [bid] 1).isNone
#guard Bid.topBidIndices [⟨3, 1, maxAmount, 0, 0⟩, ⟨4, maxAmount, 1, 0, 0⟩] == some [1, 0]
#guard (Schedule.nextIntervalTargetAfter { standard with totalBudget := 1 } 0) == some 1
#guard (Schedule.budgetReleasedBy { standard with totalBudget := maxAmount } 11_200).isNone
#guard Schedule.budgetReleasedBy { standard with totalBudget := maxAmount } 100_000 == some maxAmount

#guard Bid.compareFraction 1 0 1 1 == none
#guard Bid.compareFraction 2 3 8 12 == some .eq
#guard Bid.compareFraction 1 2 2 3 == some .lt
#guard Bid.compareFraction 13 21 8 13 == some .gt
#guard Bid.compareFraction maxAmount (maxAmount-1) (maxAmount-1) (maxAmount-2) == some .lt
#guard Bid.topBidIndices [bid, bid] == some [0,1]

end DecisionGov.TwapTests
