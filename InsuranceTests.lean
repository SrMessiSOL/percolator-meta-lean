import DecisionGov.Insurance

/-! Base-unit examples for current-layout, full Genesis insurance retirement. -/
set_option autoImplicit false
namespace DecisionGov.InsuranceTests
open Insurance

private def first := deposit (start .principal) 1 100
private def summary (s : Option Exit) :=
  s.map fun e => (e.nominal, e.paid, e.pool.insurance, e.pool.outstanding)
private def out (s : Option Pool) (owner : Nat) :=
  s.bind fun p => retire p owner true
private def afterLoss (policy : Policy) (funds : Nat) : Option Pool := do
  let p ← deposit (start policy) 1 100
  observe p funds

#guard virtualShares 0 == 1000000
#guard virtualShares 1 == 500000
#guard virtualShares 7 == 7813
#guard virtualShares 19 == 2
#guard virtualShares 20 == 1
#guard virtualShares (2^20 - 1) == 1
#guard (deposit (start .principal) 0 100).isNone
#guard (deposit (start .principal) (2^256) 1).isNone
#guard (deposit (start .principal) 1 0).isNone
#guard (deposit (start .principal) 1 (2^64)).isNone
#guard (observe (start .principal) (2^64)).isNone
#guard (first.map fun p => (p.totalShares, p.outstanding, principalOf p 1)) ==
  some (100000000, 100, 100)
#guard (first.bind fun p => retire p 1 false).isNone
#guard (out first 2).isNone
#guard summary (out first 1) == some (100, 100, 0, 0)
#guard ((out first 1).bind fun e => retire e.pool 1 true).isNone
#guard ((out first 1).bind fun e => deposit e.pool 1 1).isNone
#guard ((out first 1).map fun e => e.sharesBurned) == some 100000000

-- Upside remains in a principal pool. Under the surplus policy it accrues
-- to the holders who actually carried risk, modulo the virtual offset.
#guard summary (out (afterLoss .principal 150) 1) == some (100, 100, 50, 0)
#guard summary (out (afterLoss .withSurplus 150) 1) == some (100, 149, 1, 0)
#guard summary (out (afterLoss .principal 50) 1) == some (100, 50, 0, 0)
#guard summary (out (afterLoss .withSurplus 50) 1) == some (100, 50, 0, 0)
#guard summary (out (afterLoss .principal 0) 1) == some (100, 0, 0, 0)

private def late (policy : Policy) (funds : Nat) :=
  (afterLoss policy funds).bind fun p => deposit p 2 100
private def laterExit (policy : Policy) (funds : Nat) :=
  (out (late policy funds) 1).bind fun e => retire e.pool 2 true

-- Reference tenure example, subledger/src/lib.rs:4081. Full pricing shares
-- for the late deposit reflect pre-existing yield in the with-surplus case.
#guard ((late .withSurplus 150).map fun p => p.totalShares) == some 166887417
#guard summary (out (late .withSurplus 150) 1) == some (100, 149, 101, 100)
#guard summary (laterExit .withSurplus 150) == some (100, 99, 2, 0)
#guard ((laterExit .withSurplus 150).map fun e => e.pool.totalShares) == some 2000000
#guard ((late .principal 150).map fun p => p.totalShares) == some 200000000
#guard summary (laterExit .principal 150) == some (100, 100, 50, 0)
#guard ((laterExit .principal 150).map fun e => e.pool.totalShares) == some 0
#guard ((late .principal 50).map fun p => p.totalShares) == some 298039215
#guard summary (out (late .principal 50) 1) == some (100, 50, 100, 100)
#guard summary (laterExit .principal 50) == some (100, 99, 1, 0)
#guard ((out (late .principal 50) 1).map fun e => e.sharesBurned) == some 99019607

-- Extinct shares cannot take later deposits, even if an old owner tops up.
#guard ((late .principal 0).map fun p => (p.generation, p.scale, p.totalShares,
  p.outstanding, principalOf p 1)) == some (1, 0, 100000000, 200, 100)
#guard summary (out (late .principal 0) 1) == some (100, 0, 100, 100)
#guard summary (laterExit .principal 0) == some (100, 100, 0, 0)
#guard summary (out (late .withSurplus 0) 2) == some (100, 100, 0, 100)
#guard summary ((out (late .withSurplus 0) 2).bind fun e => retire e.pool 1 true) ==
  some (100, 0, 0, 0)
private def topped := (afterLoss .principal 0).bind fun p => deposit p 1 50
#guard summary (out topped 1) == some (150, 50, 0, 0)

-- Ratio-preserving rounding reserve, subledger/src/lib.rs:3665–3686.
private def dust : Option Pool := do
  let p ← deposit (start .principal) 1 3
  let p ← deposit p 2 1
  observe p 3
#guard ((out dust 2).map fun e => (e.paid, e.sharesRetired, e.sharesBurned)) ==
  some (0, 1000000, 0)
#guard summary ((out dust 2).bind fun e => retire e.pool 1 true) == some (3, 2, 1, 0)
#guard safeBurn 7000000 7 0 7000000 1000000 == 7000000

-- A deposit worth ten immediately may cost eleven atoms but cannot cost
-- fifteen. A zero-share or zero-redemption deposit is never accepted.
private def expensive := observe (start .withSurplus) 10000000
#guard (expensive.bind fun p => deposit p 1 1).isNone
#guard (expensive.bind fun p => deposit p 1 15).isNone
#guard (expensive.bind fun p => deposit p 1 11).isSome

-- Same capacity pressure as the upstream rescaling test with room for one
-- additional unit of nominal principal. Position updates are lazy.
private def large : Pool :=
  let shares := ((2^128 - 1) / 4) * 3
  { policy := .principal, insurance := 1, outstanding := 1, totalShares := shares,
    generation := 7, positions := [⟨1, 1, shares, 7, 0⟩] }
private def scaled := deposit large 2 1
#guard (scaled.map fun p => (p.generation, p.scale, p.outstanding)) == some (7, 1, 2)
#guard summary (out scaled 1) == some (1, 1, 1, 1)
#guard summary (out scaled 2) == some (1, 1, 1, 1)
#guard ((scaled.bind fun p => observe p 0).bind fun p =>
  (deposit p 3 5).map fun q => (q.generation, q.scale, q.totalShares)) == some (8, 0, 5000000)
#guard (deposit {large with insurance := 0, generation := 2^20 - 1} 2 5).isNone
#guard (deposit {large with scale := 2^20 - 1} 2 5).isNone
#guard (deposit {large with outstanding := 2^64 - 1} 2 1).isNone
#guard (retire {large with generation := 6} 1 true).isNone
private def maxDeposit := deposit (start .principal) 7 (2^64 - 1)
#guard summary (out maxDeposit 7) == some (2^64 - 1, 2^64 - 1, 0, 0)

end DecisionGov.InsuranceTests
