import DecisionGov.Genesis

open DecisionGov.Bootstrap DecisionGov.Genesis

/- All examples assume six decimals, a separate source of proposal stake
   and synthetic evidence. These are scenario parameters, not defaults. -/
def unit6 : Nat := 1000000
def examplePlan : Plan :=
  ⟨⟨10 * unit6, unit6⟩, 10000, ⟨50000 * unit6, 5000 * unit6, 100 * unit6⟩⟩
def evidence : Evidence := ⟨true, true, true, true, true, true, true, true, true⟩
def funds (quote : Nat) (gift : Nat := 0) (coin : Nat := 100000) : Balances :=
  { claimedCoin := coin * unit6, settledQuote := quote * unit6, voluntaryQuote := gift * unit6 }
def observe (q : Pool) (stake : Nat) : Observed := ⟨q, stake, true, true, true, true⟩
def fullSpot : Pool := ⟨100000 * unit6, 10000 * unit6⟩
def fullStake : Nat := 100 * unit6

#guard minimumLots examplePlan == 10000
#guard assess examplePlan (funds 0) evidence == .insufficientSpot
#guard assess examplePlan (funds 3000) evidence == .spotOnly
#guard missing examplePlan (funds 3000) == ⟨0, 7000 * unit6⟩
#guard missing examplePlan (funds 10000 0 70000) == ⟨30000 * unit6, 0⟩
#guard (planDeposit examplePlan (funds 3000) evidence).isNone
#guard assess examplePlan { (funds 0) with insurancePrincipal := 10^12, pledgedQuote := 10^12 } evidence == .insufficientSpot
#guard assess examplePlan { (funds 3000) with unrealizedSurplus := 10^12 } evidence == .spotOnly
#guard planDeposit examplePlan (funds 3000 7000) evidence == some fullSpot
#guard planDeposit examplePlan (funds 30000 0 300000) evidence == some fullSpot
#guard assess examplePlan (funds 10000) { evidence with sameProvider := false } == .holdForAuthority
#guard assess examplePlan (funds 10000) { evidence with providerIsDaoVault := false } == .holdForAuthority
#guard assess examplePlan (funds 10000) { evidence with positionAuthorityIsDaoVault := false } == .holdForAuthority
#guard assess examplePlan (funds 10000) { evidence with genesisAuthorityVerified := false } == .holdForAuthority
#guard assess examplePlan (funds 10000) { evidence with initialDepositOnly := false } == .holdForAuthority
#guard assess examplePlan (funds 10000) { evidence with allocationClaimed := false } == .holdForAuthority
#guard assess { examplePlan with maxLots := 9999 } (funds 10000) evidence == .capBelowMinimum
#guard assess { examplePlan with lot := ⟨0, 1⟩ } (funds 10000) evidence == .invalidInput
#guard assess examplePlan { (funds 0) with settledQuote := 2^64-1, voluntaryQuote := 1 } evidence == .invalidInput
#guard minimumLots ⟨⟨3, 7⟩, 50000, ⟨0, 0, 0⟩⟩ == 14286
#guard assess ⟨⟨1, 1⟩, 100000, ⟨0, 0, 0⟩⟩ { claimedCoin := 100000, settledQuote := 99999 } evidence == .insufficientSpot
#guard assess ⟨⟨1, 1⟩, 100000, ⟨0, 0, 0⟩⟩ { claimedCoin := 100000, settledQuote := 100000 } evidence == .canFund
#guard passesPreflight examplePlan.requirements (observe fullSpot fullStake)
#guard !passesPreflight examplePlan.requirements (observe fullSpot (fullStake-1))
#guard !passesPreflight examplePlan.requirements (observe ⟨fullSpot.base, fullSpot.quote-1⟩ fullStake)
#guard !passesPreflight examplePlan.requirements { (observe fullSpot fullStake) with confirmedDaoPosition := false }
#guard !passesPreflight examplePlan.requirements { (observe fullSpot fullStake) with draftForThisDao := false }

def report (b : Balances) : IO Unit := do
  let q := proposed examplePlan b
  let gap := missing examplePlan b
  let half := allocation q
  IO.println s!"{b.claimedCoin/unit6} COIN, {b.settledQuote/unit6} settled + {b.voluntaryQuote/unit6} donated USDC -> {repr (assess examplePlan b evidence)}"
  IO.println s!"  candidate spot {q.base/unit6} COIN + {q.quote/unit6} USDC, gap {gap.base/unit6} COIN + {gap.quote/unit6} USDC"
  IO.println s!"  half if deposited (raw units): {half.base} COIN units + {half.quote} USDC units"
  IO.println s!"  conservative deposit proposed: {(planDeposit examplePlan b evidence).isSome}"

def grid : IO Unit := do
  -- Each row carries a counterfactual deposit, the gap, and three outcomes.
  -- The two USDC sources are fungible after settlement and eligibility checks.
  for threshold in [1000, 3000, 5000] do
    let p := { examplePlan with
      requirements := ⟨10 * threshold * unit6, threshold * unit6, fullStake⟩ }
    for i in [:21] do
      for j in [:41] do
        let b := funds (j * 500) 0 (i * 5000)
        let q := proposed p b
        let half := allocation q
        let gap := missing p b
        let spot := match assess p b evidence with
          | .canFund | .spotOnly => 1
          | .insufficientSpot => 0
          | _ => 2
        let ok := (planDeposit p b evidence).isSome
        let authMissing := { evidence with genesisAuthorityVerified := false }
        unless spot < 2 && (planDeposit p b authMissing).isNone &&
            !passesPreflight p.requirements (observe q 0) &&
            ok == passesPreflight p.requirements (observe q fullStake) do
          throw (IO.userError "grid invariant failed")
        IO.println s!"{q.base/unit6},{q.quote/unit6},{half.base/unit6},{half.quote/unit6},{gap.base/unit6},{gap.quote/unit6},{spot},{if ok then 1 else 0}"

/-- Optional arguments in whole tokens, in the order shown in the error. -/
def main (args : List String) : IO Unit := do
  if args == ["--grid"] then return ← grid
  IO.println "Synthetic DAO only. Fixed example ratio 10 COIN per USDC, 10000 USDC cap. Stakes excluded."
  match args with
  | [] => for b in [funds 0, funds 3000, funds 10000, funds 3000 7000] do report b
  | [c, s, v] =>
    let some coin := c.toNat? | throw (IO.userError "Invalid COIN amount")
    let some quote := s.toNat? | throw (IO.userError "Invalid settled USDC")
    let some gift := v.toNat? | throw (IO.userError "Invalid donated USDC")
    let b := funds quote gift coin
    unless valid examplePlan b do throw (IO.userError "Amounts exceed u64 token balances")
    report b
  | _ => throw (IO.userError "Expected whole amounts: claimed-COIN settled-USDC donated-USDC")
