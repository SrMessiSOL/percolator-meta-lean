import DecisionGov.NoWinner

set_option autoImplicit false
namespace DecisionGov.NoWinnerTests
open Election NoWinner

-- Trigger slots are [120, 130). Both proposals allocate all 1,000 COIN.
private def base : Option State := do
  let s ← start 100 10 20 8 1_000
  let s ← register s 100 71 71 1 [⟨11, 1_000⟩]
  let s ← register s 100 72 72 2 [⟨22, 1_000⟩]
  let s ← deposit s 101 11 50
  deposit s 102 22 50

private def half := base.bind fun s => back s 110 11 1 0 50
private def tie := half.bind fun s => back s 111 22 2 0 50
private def majority := half.bind fun s => back s 111 22 1 0 50

-- These checks also rule out a failed setup being mistaken for a refusal.
#guard (base.map fun s => (outstanding s, voted s, s.triggerEnd)) == some (100, 0, 130)
#guard (half.map fun s => (voted s, support s 1)) == some (50, 50)
#guard (tie.map fun s => (voted s, support s 1, support s 2)) == some (100, 50, 50)
#guard (majority.map fun s => (voted s, support s 1)) == some (100, 100)
#guard (base.bind fun s => trigger s 120 1).isNone
#guard (half.bind fun s => trigger s 129 1).isNone
#guard (tie.bind fun s => trigger s 129 1).isNone
#guard (tie.bind fun s => trigger s 129 2).isNone

-- A majority does not automatically seal. Even one slot of delay can be decisive.
private def justInTime := majority.bind fun s => trigger s 129 1
#guard (justInTime.bind fun s => s.winner) == some 1
#guard (justInTime.bind fun s => claim s 136 11 11).isSome
#guard (justInTime.bind fun s => burn s 137).map Distribution.State.burned == some 1_000
#guard (majority.bind fun s => trigger s 130 1).isNone
#guard (majority.bind fun s => claim s 130 11 11).isNone
#guard (majority.bind fun s => burn s (2^64 - 1)).isNone

-- Owner exits at the boundary change the live denominator without reviving the vote.
private def exitOne : Option State := do
  let s ← tie
  let s ← retract s 130 22 2 0
  withdraw s 130 22 50

#guard (tie.bind fun s => withdraw s 130 22 50).isNone
#guard (exitOne.map fun s => (outstanding s, voted s, support s 1)) == some (50, 50, 50)
#guard (exitOne.bind fun s => trigger s 130 1).isNone
#guard (exitOne.bind fun s => trigger s 999 1).isNone
#guard (exitOne.bind fun s => claim s 999 11 11).isNone
#guard (exitOne.bind fun s => burn s 999).isNone

-- Terminal retirement also preserves an unsealed vault.
#guard (tie.bind fun s => retire s 129 22 true).isNone
#guard (tie.bind fun s => retire s 130 22 false).isNone
private def retired : Option State := do
  let s ← tie
  let s ← retire s 130 22 true
  retire s 131 11 true
#guard (retired.map fun s => (s.refundsStarted, outstanding s, voted s)) == some (true, 0, 0)
#guard (retired.map fun s => (s.winner, s.award, s.supply)) == some (none, none, 1_000)
#guard (retired.bind fun s => step s 132 (.trigger 1)).isNone
#guard (retired.bind fun s => step s 132 (.claim 11 11)).isNone
#guard (retired.bind fun s => step s 1_000 .burn).isNone

end DecisionGov.NoWinnerTests
