import DecisionGov.Subledger

/-! Decoded subledger boundary cases and the upstream small-domain grids. -/
set_option autoImplicit false
namespace DecisionGov.SubledgerTests
open Subledger Accounting

#guard encodeU40 0x0504030201 == some [1,2,3,4,5]
#guard encodeU40 u40Max == some [255,255,255,255,255]
#guard (encodeU40 (u40Max + 1)).isNone
#guard (decodeU40 [1,2,3,4]).isNone
#guard (decodeU40 [1,2,3,4,5,6]).isNone
#guard (encodeU40 u40Max).bind decodeU40 == some u40Max
#guard decodePositionField [0,0,0,0,0] true true 0 == some (.terminal none)
#guard decodePositionField [1,0,0,0,0] true true 0 == some (.terminal (some 0))
#guard decodePositionField [1,0,0,0,0] false false 8 == some (.generation 1)
#guard (decodePositionField [1,0,0,0,0] true false 0).isNone
#guard (decodePositionField [1,0,0,0,0] true true 1).isNone
#guard (encodePositionField (.terminal (some u40Max))).isNone
#guard encodePositionField (.terminal (some (terminalReturnSlot max64))) == encodeU40 u40Max
#guard encodeShareGeneration (2^20-1) (2^20-1) == some u40Max
#guard (encodeShareGeneration (2^20) 0).isNone
#guard (encodeShareGeneration 0 (2^20)).isNone
#guard (shareGenerationParts (2^40)).isNone

-- Upstream 20e18 test product exceeds u128, though the quotient fits.
private def amount : Nat := 20000000000000000000
private def shares := amount * 1000000
#guard wideMulDivFloor shares (amount+1) (shares+1000000) == some amount
#guard wideMulDivFloor amount (shares+1000000) (amount+1) == some shares
#guard wideMulDivCeil shares (amount+2) (shares+1000000) == some (amount+1)
#guard wideMulDivRem max128 max128 max128 == some (max128,0)
#guard wideMulDivRem (max128-1) (max128-1) (max128-2) == some (max128,1)
#guard (wideMulDivCeil (max128-1) (max128-1) (max128-2)).isNone
#guard (wideMulDivFloor max128 max128 1).isNone
#guard (wideMulDivFloor 1 1 0).isNone
#guard (wideMulDivRem (max128+1) 1 2).isNone
#guard mulDivFloor max64 max64 1 == some 1
#guard payout .principal 150 100 40 == some 40
#guard payout .principal 50 100 60 == some 30
#guard payout .withSurplus 150 100 40 == some 60
#guard (payout .principal 100 0 10).isNone
#guard (payout .principal 100 100 0).isNone
#guard (payout .principal 100 100 101).isNone
#guard !ownerClaimsCleared .principal 0 1
#guard ownerClaimsCleared .withSurplus 0 1
#guard !ownerClaimsCleared .withSurplus 1 0

private def bal (l lc r rc cap : Nat) : InsuranceAssetBalance :=
  ⟨⟨⟨l, lc⟩, ⟨r, rc⟩⟩, l + r, cap⟩
private def equal := bal 100 100 100 100 200
private def reserved := bal 100 10 100 100 110
private abbrev plan := insuranceWithdrawalPlan

#guard plan equal 80 ⟨40,40⟩ == some ⟨140,⟨60,0⟩⟩
#guard plan (bal 100 100 300 300 400) 80 ⟨40,40⟩ == some ⟨140,⟨60,0⟩⟩
#guard plan reserved 80 ⟨40,40⟩ == some ⟨80,⟨0,0⟩⟩
#guard (plan reserved 111 ⟨56,55⟩).isNone
#guard plan (bal 100 100 100 100 150) 50 ⟨25,25⟩ == some ⟨125,⟨75,0⟩⟩
#guard plan (bal 150 150 250 250 400) 120 ⟨40,40⟩ == some ⟨217,⟨97,0⟩⟩
#guard plan equal 21 ⟨30,10⟩ == some ⟨106,⟨85,0⟩⟩
#guard (plan equal 0 ⟨1,0⟩).isNone
#guard (plan equal 1 ⟨0,0⟩).isNone
#guard (plan equal 1 ⟨max128,1⟩).isNone
#guard routeWithdrawal (.live equal true false) 80 0 == some ⟨0,⟨0,0⟩⟩
#guard (routeWithdrawal (.live equal true true) 80 80).isNone
#guard (routeWithdrawal (.live equal false false) 80 80).isNone
#guard routeWithdrawal (.live reserved false false) 80 80 == some ⟨80,⟨0,0⟩⟩
#guard routeWithdrawal (.live equal false true) 3 1 == some ⟨1,⟨0,0⟩⟩
#guard routeWithdrawal .resolved 80 80 == some ⟨80,⟨0,0⟩⟩
#guard (routeWithdrawal (.live (bal max64 max64 max64 max64 (2*max64)) false true) 2 2).isNone

private def through31 (f : Nat → Bool) := (List.range 32).all f
private def roundTrips := through31 fun before => through31 fun n =>
  let d := balancedInsuranceDomains before
  let credit := insuranceDepositDomainDelta d n
  let after := (⟨d.long + credit.long, d.short + credit.short⟩ : Domains Nat)
  insuranceWithdrawDomainDelta after n == credit
#guard roundTrips

private def gap (l r : Nat) := l - r + (r - l)
private def routing := through31 fun l => through31 fun r => through31 fun n =>
  let up := insuranceDepositDomainDelta ⟨l,r⟩ n
  let down := insuranceWithdrawDomainDelta ⟨l,r⟩ n
  let bound := max (gap l r - n) 1
  decide (gap (l + up.long) (r + up.short) ≤ bound ∧ (n ≤ l + r →
    down.long ≤ l ∧ down.short ≤ r ∧ gap (l - down.long) (r - down.short) ≤ bound))
#guard routing

private def gen (reset scale : Nat) := reset + scale * generationBase
#guard insuranceVirtualShares (gen 0 0) == some 1000000
#guard insuranceVirtualShares (gen 7 19) == some 2
#guard insuranceVirtualShares (gen 7 20) == some 1
#guard insuranceVirtualShares u40Max == some 1
#guard rescaleInsuranceShares ⟨7,5⟩ == some ⟨gen 7 1,3⟩
#guard (rescaleInsuranceShares ⟨7,1⟩).isNone
#guard (rescaleInsuranceShares ⟨u40Max,4⟩).isNone
#guard beginFullyImpairedRecapitalization ⟨gen 11 9,2^120⟩ 1 0 == some ⟨12,0⟩
#guard beginFullyImpairedRecapitalization ⟨gen 11 9,100⟩ 0 0 == some ⟨gen 11 9,0⟩
#guard (beginFullyImpairedRecapitalization ⟨u40Max,100⟩ 1 0).isNone
#guard movePositionToCurrentShareGeneration ⟨gen 11 9,2^119⟩ 12 == some (⟨12,0⟩,false)
#guard movePositionToCurrentShareGeneration ⟨7,max128⟩ (gen 7 128) ==
  some (⟨gen 7 128,0⟩,true)
#guard (movePositionToCurrentShareGeneration ⟨gen 7 1,5⟩ 7).isNone
#guard (movePositionToCurrentShareGeneration ⟨7,5⟩ 6).isNone
#guard sharesToRetire ⟨7,121⟩ (gen 7 1) 5 13 == some 23
#guard sharesToRetire ⟨7,121⟩ 8 13 13 == some 0

private def scaleTrial : Option Bool := do
  let pool : Shares := ⟨7,(max128 / 4) * 3⟩
  let (next, minted, offset) ← mintInsuranceSharesWithCapacity pool 1 1
  let (pos, active) ← movePositionToCurrentShareGeneration pool next.generation
  return next.generation == gen 7 1 && active && offset == 500000 &&
    Insurance.redeem pos.shares 1 next.shares offset == 1 &&
    Insurance.redeem minted 2 (next.shares + minted) offset == 1 &&
    decide (next.shares + minted + offset ≤ max128)
#guard scaleTrial == some true

private def lazyScaling := through31 fun scale =>
  let v := Insurance.virtualShares scale
  let v' := Insurance.virtualShares (scale+1)
  (List.range 127).all fun k =>
    let total := k + 2
    let next := (total + 1) / 2
    (List.range (total+1)).all fun s =>
      decide (s / 2 ≤ next ∧ s / 2 * (total + v) ≤ s * (next + v'))
#guard lazyScaling

end DecisionGov.SubledgerTests
