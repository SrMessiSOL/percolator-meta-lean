import DecisionGov.Rewards

/-! Executable checks of the decoded reward-epoch transitions, in integer atoms. -/
set_option autoImplicit false
namespace DecisionGov.RewardTests
open Rewards

-- Includes the upstream distribution_is_pro_rata_and_never_over_allocates vectors.
#guard pointsToAmount 1000000 30 100 == 300000
#guard pointsToAmount 1000000 70 100 == 700000
#guard pointsToAmount 1000000 1 0 == 0
#guard pointsToAmount 50 11 10 == 0
#guard pointsToAmount 20 1 3 == 6
#guard pointsToAmount max64 max128 max128 == max64
#guard pointsToAmount max64 (max128 - 1) max128 == max64 - 1
#guard pointsToAmount max64 (2^127) max128 == 2^63 - 1
#guard replaceCohortPoints max128 2 2 == some max128
#guard (replaceCohortPoints max128 2 3).isNone
#guard (replaceCohortPoints 5 6 4).isNone
#guard capResidualPoints 51 17 8 == some 24
#guard capResidualPoints 51 17 20 == some 51
#guard (capResidualPoints 50 17 8).isNone
#guard traderLiveCap 80 50 100 90 == 40
#guard traderLiveCap 80 50 12 90 == 12
#guard traderLiveCap 80 50 500 140 == 0
#guard fundingPayerCounter max128 1 == max128
#guard [0, 1, 2, 3, 4, 7, 8, max64].map floorLog2 == [0, 0, 1, 1, 2, 2, 3, 63]

private def rules : Rules := ⟨10, 26, 4, 0, 2000, 2000, 2500, 500, 80⟩
private def start := initRewardEpoch rules 10 6
private def port : Portfolio := ⟨50, 80, 20, 40, 60⟩
private def live : Portfolio := ⟨150, 200, 40, 140, 65⟩
private def full : Witness := .position 100 5 false
private def one := start.bind fun s => registerStart s 10 1 101 11 .insurance none
private def capitalRun := do
  let s ← one
  let s ← registerStart s 10 2 102 12 .insurance none
  let s ← crystallize s 0 18 1 full
  let s ← crystallize s 0 26 1 full
  crystallize s 1 29 2 full
private def frozen := capitalRun.bind fun s => freeze s 30 20000 10000

#guard traderBps rules == 3000
#guard [.insurance, .backing, .lp, .trader, .funding].map (cohortSupply rules 9999)
  == [1999, 1999, 2499, 2999, 499]
#guard (initRewardEpoch { rules with insuranceBps := 5001 } 1 1).isNone
#guard (initRewardEpoch { rules with feeBps := 10001 } 1 1).isNone
#guard (initRewardEpoch { rules with window := 0 } 1 1).isNone
#guard (initRewardEpoch { rules with stop := max64 - 3 } 1 1).isNone
#guard (initRewardEpoch rules 11 1).isNone
#guard (initRewardEpoch rules 1 0).isNone
#guard (initRewardEpoch rules 1 7).isNone
#guard (start.bind fun s => registerStart s 26 1 101 11 .lp (some port)).isNone
#guard (start.bind fun s => registerStart s 9 1 101 11 .lp (some port)).isNone
#guard (start.bind fun s => registerStart s 10 1 0 11 .lp (some port)).isNone
#guard (one.bind fun s => crystallize s 0 26 2 full).isNone
#guard (one.bind fun s => crystallize s 0 30 1 full).isNone
#guard (one.bind fun s => crystallize s 0 29 1 (.terminal 80 5 none)).isNone
#guard ((one.bind fun s => crystallize s 0 29 1 (.terminal 80 5 (some 18))).map
  (cohortPoints · .insurance)) == some 240
#guard ((one.bind fun s => crystallize s 0 26 1 (.terminal 80 5 none)).map
  (cohortPoints · .insurance)) == some 0
#guard (capitalRun.map (cohortPoints · .insurance)) == some 800
#guard (capitalRun.bind fun s => freeze s 29 20000 10000).isNone
#guard (capitalRun.bind fun s => freeze s 30 20000 0).isNone
#guard (capitalRun.bind fun s => claim s 0 1 101 false full).isNone
#guard (frozen.bind fun s => crystallize s 0 30 1 full).isNone
#guard (frozen.bind fun s => freeze s 31 20000 10000).isNone
#guard (frozen.bind fun s => claim s 0 2 101 false full).isNone
#guard (frozen.bind fun s => claim s 0 1 102 false full).isNone
#guard (frozen.bind fun s => claim s 0 1 101 false .closedLP).isNone

private def takeCapital (w : Witness) := frozen.bind fun s => claim s 0 1 101 false w
#guard ((takeCapital full).map Prod.snd) == some ⟨1000, 0, 1000⟩
#guard ((takeCapital (.position 50 5 false)).map Prod.snd) == some ⟨500, 0, 500⟩
#guard ((takeCapital (.position 200 22 false)).map Prod.snd) == some ⟨500, 0, 500⟩
#guard ((takeCapital (.position 200 27 false)).map Prod.snd) == some ⟨0, 0, 0⟩
#guard ((takeCapital (.terminal 60 5 none)).map Prod.snd) == some ⟨600, 0, 600⟩
private def exitClaim := takeCapital (.position 100 5 true)
#guard (exitClaim.map Prod.snd) == some ⟨0, 0, 0⟩
#guard (exitClaim.bind fun p => claim p.1 0 1 101 false full).isNone
#guard ((exitClaim.bind fun p => claim p.1 1 2 102 false full).map
  (fun p => (p.1.vault, cohortPoints p.1 .insurance))) == some (9000, 800)

private def fixed := initRewardEpoch { rules with expected := 500 } 1 1
#guard (fixed.bind fun s => freeze s 30 500 500).isSome
#guard (fixed.bind fun s => freeze s 30 501 500).isNone
#guard (fixed.bind fun s => freeze s 30 500 499).isNone

private def flowRun := do
  let s ← start
  let s ← registerStart s 10 1 101 11 .trader (some port)
  let s ← registerStart s 10 1 101 11 .funding (some port)
  let s ← registerStart s 10 2 102 12 .lp (some port)
  let s ← crystallize s 0 26 9 (.flows live)
  let s ← crystallize s 1 26 9 (.flows live)
  crystallize s 2 26 9 (.flows live)
private def reduced := flowRun.bind fun s =>
  crystallize s 0 27 9 (.flows { live with loss := 400, spent := 70 })
private def endFlow := reduced.bind fun s => freeze s 30 20000 10000
#guard (flowRun.map fun s => (cohortPoints s .trader, cohortPoints s .funding,
  cohortPoints s .lp)) == some (400, 105, 400)
#guard (flowRun.bind fun s => crystallize s 1 27 9 (.flows live)).isNone
#guard (flowRun.bind fun s => crystallize s 2 27 9 (.flows live)).isNone
#guard (reduced.map (cohortPoints · .trader)) == some 280
#guard (endFlow.bind fun s => claim s 0 99 101 false .closedLP).isNone
#guard (endFlow.bind fun s => claim s 1 99 101 true .noPortfolio).isNone
#guard (endFlow.bind fun s => claim s 1 99 1 false .noPortfolio).isNone
#guard (endFlow.bind fun s => claim s 1 99 101 false (.flows live)).isNone
#guard ((endFlow.bind fun s => claim s 1 99 101 false .noPortfolio).map Prod.snd)
  == some ⟨500, 4, 496⟩
#guard ((endFlow.bind fun s => claim s 2 99 102 false .closedLP).map Prod.snd)
  == some ⟨2500, 20, 2480⟩
#guard ((endFlow.bind fun s => claim s 0 99 101 false
  (.flows { live with loss := 500, spent := 105 })).map Prod.snd) == some ⟨1500, 12, 1488⟩
#guard payment rules .funding 1 == ⟨1, 1, 0⟩
#guard payment rules .lp 126 == ⟨126, 2, 124⟩
#guard payment rules .backing 126 == ⟨126, 0, 126⟩

private def lp := start.bind fun s => registerStart s 10 1 101 11 .lp (some port)
#guard (lp.bind fun s => registerStart s 11 1 101 11 .trader (some port)).isNone
#guard (lp.bind fun s => crystallize s 0 26 99 (.flows { live with received := max128 })).isNone
end DecisionGov.RewardTests
