import DecisionGov.Election

/-! Genesis voting tests. Deposits run over [100, 110), backing closes at
    120, and the unsealed fallback starts at 130. All values are base units. -/
set_option autoImplicit false

namespace DecisionGov.ElectionTests
open Election

private def planA : Distribution.Plan := [⟨701, 650⟩, ⟨702, 350⟩]
private def planB : Distribution.Plan := [⟨703, 1000⟩]
private def initial := start 100 10 20 8 1000
private def registered : Option State := do
  let s ← initial
  let s ← register s 100 71 71 1 planA
  register s 100 72 72 2 planB

-- Schedule validity and checked addition of both terminal boundaries.
#guard initial.isSome
#guard registered.isSome
#guard (start 100 0 20 8 1000).isNone
#guard (start 100 21 20 8 1000).isNone
#guard (start 100 10 20 0 1000).isNone
#guard (start 100 10 20 8 0).isNone
#guard (start 100 10 20 8 (2^64)).isNone
#guard (start (2^64 - 20) 10 20 8 1000).isNone
#guard (start (2^64 - 30) 10 20 8 1000).isNone

-- Only the creator can register a complete, immutable allocation.
#guard (initial.bind fun s => register s 100 72 71 1 planA).isNone
#guard (initial.bind fun s => register s 100 71 71 1 []).isNone
#guard (initial.bind fun s => register s 100 71 71 1 [⟨701, 999⟩]).isNone
#guard (initial.bind fun s => register s 100 71 71 1 [⟨701, 1001⟩]).isNone
#guard (initial.bind fun s => register s 100 71 71 1 [⟨701, 500⟩, ⟨701, 500⟩]).isNone
#guard (registered.bind fun s => register s 101 71 71 1 planB).isNone

private def first := registered.bind fun s => deposit s 100 11 40
private def firstVote := first.bind fun s => back s 100 11 1 0 40
private def topped := firstVote.bind fun s => deposit s 109 11 20
private def refreshed := topped.bind fun s => back s 110 11 1 0 60

#guard (initial.bind fun s => deposit s 99 11 40).isNone
#guard (registered.bind fun s => deposit s 100 11 0).isNone
#guard (registered.bind fun s => deposit s 110 11 40).isNone
#guard (registered.bind fun s => deposit s 101 11 (2^64)).isNone
#guard (first.bind fun s => deposit s 101 12 (2^64 - 40)).isNone
#guard (first.bind fun s => deposit s 101 11 (2^64 - 40)).isNone
#guard (first.bind fun s => back s 101 99 1 0 40).isNone
#guard (first.bind fun s => back s 101 11 9 0 40).isNone
#guard (first.bind fun s => back s 101 11 1 1 40).isNone
#guard (first.bind fun s => back s 101 11 1 0 39).isNone
#guard (first.bind fun s => back s 120 11 1 0 40).isNone
#guard (first.bind fun s => withdraw s 101 11 41).isNone
#guard (firstVote.map fun s => (outstanding s, voted s, support s 1)) == some (40, 40, 40)
#guard (firstVote.bind fun s => withdraw s 101 11 1).isNone
#guard (firstVote.bind fun s => back s 101 11 2 0 40).isNone
#guard (topped.map fun s => (outstanding s, voted s, support s 1)) == some (60, 40, 40)
#guard (topped.bind fun s => back s 110 11 1 0 40).isNone
#guard (topped.bind fun s => back s 108 11 1 0 60).isNone
#guard (refreshed.map fun s => (outstanding s, voted s, support s 1)) == some (60, 60, 60)
#guard (refreshed.bind fun s => back s 111 11 1 0 60).isNone
#guard (refreshed.bind fun s => retract s 111 11 1 0).isNone
#guard (refreshed.bind fun s => retract s 111 11 2 1).isNone

private def unlocked := refreshed.bind fun s => retract s 111 11 1 1
private def switched := unlocked.bind fun s => back s 119 11 2 2 60

#guard (unlocked.map fun s => (voted s, support s 1, outstanding s)) == some (0, 0, 60)
#guard (unlocked.bind fun s => back s 119 11 2 1 60).isNone
#guard (switched.map fun s => (voted s, support s 1, support s 2)) == some (60, 0, 60)
#guard (switched.bind fun s => retract s 119 11 2 2).isSome
#guard (switched.bind fun s => trigger s 119 2).isNone
#guard (switched.bind fun s => trigger s 120 1).isNone
#guard (switched.bind fun s => trigger s 120 2).isSome
#guard (switched.bind fun s => trigger s 129 2).isSome
#guard (switched.bind fun s => trigger s 130 2).isNone

-- Half the outstanding principal voted. Losing one unvoted unit makes
-- the quorum strict without changing a single ballot.
private def half := firstVote.bind fun s => deposit s 102 22 40
private def reduced := half.bind fun s => withdraw s 115 22 1
private def won := reduced.bind fun s => trigger s 120 1
private def afterVote := won.bind fun s => retract s 121 11 1 0

#guard (half.map fun s => (outstanding s, voted s)) == some (80, 40)
#guard (half.bind fun s => trigger s 120 1).isNone
#guard (reduced.map fun s => (outstanding s, voted s)) == some (79, 40)
#guard (won.bind fun s => s.winner) == some 1
#guard ((won.bind fun s => s.award).map fun a => (a.plan, a.supply, a.sealedAt, a.deadline)) ==
  some (planA, 1000, 120, 128)
#guard (won.bind fun s => trigger s 121 1).isNone
#guard (won.bind fun s => retire s 121 11 false).isNone
#guard ((won.bind fun s => retire s 121 11 true).map fun s => (outstanding s, voted s)) == some (39, 0)
#guard (afterVote.map fun s => (s.winner, voted s, support s 1)) == some (some 1, 0, 0)
#guard (afterVote.bind fun s => s.award) == (won.bind fun s => s.award)

-- A fully participating 40/40 split cannot seal. At the refund boundary
-- the retirement removes exactly one live ballot and cannot revive a winner.
private def tie := half.bind fun s => back s 110 22 2 0 40
private def fallback := tie.bind fun s => retire s 130 11 true
private def refunded := fallback.bind fun s => retire s 131 22 true

#guard (tie.map fun s => (voted s, support s 1, support s 2)) == some (80, 40, 40)
#guard (tie.bind fun s => trigger s 120 1).isNone
#guard (tie.bind fun s => trigger s 129 2).isNone
#guard (tie.bind fun s => retire s 129 11 true).isNone
#guard (tie.bind fun s => retire s 130 11 false).isNone
#guard (fallback.map fun s => (outstanding s, voted s, support s 1, support s 2)) ==
  some (40, 40, 0, 40)
#guard (fallback.bind fun s => trigger s 130 2).isNone
#guard (fallback.bind fun s => retire s 130 11 true).isNone
#guard (refunded.map fun s => (outstanding s, voted s, s.winner, s.award)) ==
  some (0, 0, none, none)

-- A winning majority can be below half the entire pool. The two strict
-- thresholds have different denominators, and doubling must not wrap.
private def splitVote : Option State := do
  let s ← firstVote
  let s ← deposit s 101 22 30
  let s ← deposit s 102 33 30
  back s 119 22 2 0 30
private def largeVote : Option State := do
  let s ← registered
  let s ← deposit s 101 11 (2^64 - 1)
  let s ← back s 102 11 1 0 (2^64 - 1)
  trigger s 120 1

#guard (splitVote.map fun s => (outstanding s, voted s, support s 1)) == some (100, 70, 40)
#guard (splitVote.bind fun s => trigger s 120 2).isNone
#guard (splitVote.bind fun s => trigger s 120 1).isSome
#guard (largeVote.bind fun s => s.winner) == some 1

end DecisionGov.ElectionTests
