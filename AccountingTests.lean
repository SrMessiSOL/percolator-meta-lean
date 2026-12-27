import DecisionGov.Accounting

/-! Pure tests over decoded Percolator v16 values. -/
set_option autoImplicit false
namespace DecisionGov.AccountingTests
open Accounting

#guard balancedInsuranceDomains 0 == ⟨0, 0⟩
#guard balancedInsuranceDomains 1 == ⟨0, 1⟩
#guard balancedInsuranceDomains 17 == ⟨8, 9⟩
#guard balancedInsuranceDomains max128 == ⟨2^127 - 1, 2^127⟩

-- The test scale is arbitrary. As in the Rust fixture, reserve 10 atoms
-- plus one numerator on the long side and exactly 50 atoms on the short.
private def ledgers : Domains InsuranceLedger := ⟨⟨200, 20, 10001⟩, ⟨300, 100, 50000⟩⟩
private def capacity (vault : Nat) := readAssetInsuranceBalance 1000 400 vault 20 ledgers
#guard capacity 350 == some ⟨⟨⟨180, 169⟩, ⟨200, 150⟩⟩, 380, 319⟩
#guard (capacity 250).map (·.withdrawable) == some 250
#guard (readAssetInsuranceBalance 1000 400 500 450 ledgers).map (·.withdrawable) == some 0
#guard (readAssetInsuranceBalance 1000 300 500 20 ledgers).map (·.remaining) == some 300
#guard (readAssetInsuranceBalance 0 400 350 20 ledgers).isNone
#guard (readAssetInsuranceBalance 1000 400 350 20 { ledgers with long := ⟨200, 201, 0⟩ }).isNone
#guard (readAssetInsuranceBalance 1 max128 max128 0 ⟨⟨max128, 0, 0⟩, ⟨1, 0, 0⟩⟩).isNone
#guard readAssetBackingBalances 1000 ⟨2000, 5000⟩ ⟨9, 8⟩ == some ⟨⟨2, 9⟩, ⟨5, 8⟩⟩
#guard (readAssetBackingBalances 1000 ⟨2000, 5001⟩ ⟨9, 8⟩).isNone

private def balance (l r lc rc cap : Nat) : InsuranceAssetBalance :=
  ⟨⟨⟨l, lc⟩, ⟨r, rc⟩⟩, l + r, cap⟩

private abbrev plan := planInsuranceWithdrawalToDomains
-- Original long-first debit, opposite imbalances, zero payout, reservation floor.
#guard plan (balance 750 750 750 750 1500) 400 ⟨550, 550⟩ == some ⟨950, ⟨550, 0⟩⟩
#guard plan (balance 350 850 350 850 1200) 80 ⟨560, 560⟩ == some ⟨640, ⟨560, 0⟩⟩
#guard plan (balance 800 400 800 400 1200) 80 ⟨560, 560⟩ == some ⟨240, ⟨0, 160⟩⟩
#guard plan (balance 350 750 350 750 1100) 0 ⟨550, 550⟩ == some ⟨550, ⟨550, 0⟩⟩
#guard plan (balance 550 550 550 550 1100) 0 ⟨550, 550⟩ == some ⟨0, ⟨0, 0⟩⟩
#guard (plan (balance 750 750 100 750 850) 400 ⟨550, 550⟩).isNone
#guard (plan (balance 750 750 750 750 400) 400 ⟨550, 550⟩).isNone
#guard (plan (balance 2 2 1 1 3) 0 ⟨2, 2⟩).isNone
#guard (plan (balance 2 2 3 1 3) 0 ⟨2, 2⟩).isNone
#guard (plan { balance 2 2 2 2 4 with remaining := 3 } 1 ⟨1, 1⟩).isNone
#guard (plan (balance 2 2 2 2 4) 1 ⟨1, 1⟩).isNone
#guard (plan (balance max128 1 0 0 0) 0 ⟨max128, 1⟩).isNone
#guard plan (balance max128 0 max128 0 max128) max128 ⟨0, 0⟩ == some ⟨max128, ⟨0, 0⟩⟩
#guard ((capacity 250).bind fun b => plan b 250 ⟨11, 119⟩) == some ⟨250, ⟨0, 0⟩⟩

-- Brute force all possible gross debits independently of the planner. The
-- loop bounds mirror withdrawal_plan_matches_exhaustive_small_long_first_sequences.
private def reachable (l r lc cap payout x y : Nat) : Bool :=
  (List.range (cap + 1)).any fun gross =>
    let leftLong := l - min gross lc
    let leftShort := r - (gross - min gross lc)
    decide (leftLong ≤ x ∧ leftShort ≤ y ∧
      (x - leftLong) + (y - leftShort) + payout = gross)

private def through (n : Nat) (f : Nat → Bool) : Bool := (List.range (n + 1)).all f
private def exhaustive : Bool :=
  through 6 fun l => through 6 fun r =>
  through l fun lc => through r fun rc => through (lc + rc) fun cap =>
  through cap fun payout => through (l + r - payout) fun x =>
    let y := l + r - payout - x
    (plan (balance l r lc rc cap) payout ⟨x, y⟩).isSome == reachable l r lc cap payout x y

#guard exhaustive

#guard !permissionlessResolutionMatured 0 100 1000 1000
#guard !permissionlessResolutionMatured 50 100 149 149
#guard permissionlessResolutionMatured 50 100 149 150
#guard permissionlessResolutionMatured 50 100 150 149
#guard !permissionlessResolutionMatured 1 200 150 149
#guard (marketSlotCounts 0 1).isNone
#guard (marketSlotCounts 3 2).isNone
#guard validateAsset 3 4 2
#guard !validateAsset 3 4 3
#guard allSecondaryAssetsRetired 1 1 0 == some true
#guard allSecondaryAssetsRetired 4 5 2 == some false
#guard allSecondaryAssetsRetired 4 5 3 == some true
#guard (allSecondaryAssetsRetired 4 5 4).isNone
#guard marketIsLive 0 == some true
#guard marketIsLive 1 == some false
#guard (marketIsLive 2).isNone
#guard marketIsResolvedAndEmpty 1 0 0
#guard !marketIsResolvedAndEmpty 1 0 1
#guard !marketIsResolvedAndEmpty 1 1 0
#guard !marketIsResolvedAndEmpty 0 0 0
#guard !marketIsResolvedAndEmpty 2 0 0

private def blockers : List SideState :=
  [{ effectiveOI := 1 }, { bNum := 1 }, { bEpochStartNum := 1 }, { lossWeight := 1 },
   { socialLossRemainderNum := 1 }, { socialLossDustNum := 1 }, { unallocatedLoss := 1 },
   { storedPositions := 1 }, { staleAccounts := 1 }, { mode := 1 }, { pendingLossBarrier := 1 }]
#guard !assetHasPositionOrLossState ⟨{}, {}⟩
#guard blockers.all (fun side => assetHasPositionOrLossState ⟨side, {}⟩ &&
  assetHasPositionOrLossState ⟨{}, side⟩)
#guard !hasRewardTelemetry ⟨0, 0, 0, ⟨0, 0⟩, ⟨100, 100⟩⟩
#guard hasRewardTelemetry ⟨0, 0, 0, ⟨0, 1⟩, ⟨0, 0⟩⟩
#guard validPortfolioProvenance 4 4 9 9 2 1 1 17 false
#guard !validPortfolioProvenance 4 4 9 9 2 0 1 17 false
#guard validPortfolioProvenance 4 4 9 9 2 0 1 17 true
#guard !validPortfolioProvenance 4 3 9 9 2 1 1 17 true
#guard !validPortfolioProvenance 4 4 9 8 2 1 1 17 false
#guard !validPortfolioProvenance 4 4 9 9 2 1 1 16 false

end DecisionGov.AccountingTests
