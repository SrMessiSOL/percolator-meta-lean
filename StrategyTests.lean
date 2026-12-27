import DecisionGov.Strategy

/-! Synthetic values to exercise competing offers, never recommended settings. -/
set_option autoImplicit false
namespace DecisionGov.StrategyTests
open Strategy

private def small : Terms := ⟨⟨⟨25, 50000⟩, 8, ⟨50, 100000, 3⟩⟩, .spotOnly⟩
private def large : Terms := ⟨⟨⟨80, 60000⟩, 5, ⟨110, 120000, 7⟩⟩, .wait⟩
private def a : Offer := ⟨1, 101, [⟨77, 200⟩, ⟨11, 800⟩], .voluntary 77 small⟩
private def b : Offer := ⟨2, 102, [⟨800, 410⟩, ⟨22, 590⟩], .daoOwned large⟩
private def c : Offer := ⟨3, 103, [⟨77, 1000⟩], .noLP⟩

private def base := start 800 100 10 20 8 1000
private def ballot : Option Campaign := do
  let e ← base
  let e ← register e 100 101 a
  let e ← register e 100 102 b
  let e ← register e 100 103 c
  let e ← deposit e 101 11 51
  deposit e 102 22 49

private def votes (id loser : Nat) : Option Campaign := do
  let e ← ballot
  let e ← back e 103 11 id 0 51
  back e 104 22 loser 0 49

private def winA := (votes 1 2).bind fun e => trigger e 120 1
private def winB := (votes 2 1).bind fun e => trigger e 120 2
private def winC := (votes 3 2).bind fun e => trigger e 120 3

#guard ballot.isSome
#guard (base.bind fun e => register e 100 102 a).isNone
#guard (base.bind fun e => register e 100 101 { a with choice := .daoOwned small }).isNone
#guard (base.bind fun e => register e 100 102 { b with choice := .voluntary 800 large }).isNone
#guard (base.bind fun e => register e 100 101
  { a with choice := .voluntary 77 large }).isNone
#guard (base.bind fun e => register e 100 102
  { b with choice := .daoOwned { large with plan := {large.plan with maxLots := 3} } }).isNone
#guard (ballot.bind fun e => trigger e 120 1).isNone
#guard ((votes 1 2).bind fun e => register e 105 101 { a with choice := .noLP }).isNone
#guard ((votes 1 2).bind fun e => trigger e 120 2).isNone
#guard ((votes 2 1).bind fun e => trigger e 120 1).isNone
#guard (winA.map fun s => (s.winner.id, provider s, s.award.plan, assess s)) ==
  some (1, some 77, a.entries, Phase.wait)
#guard (winB.map fun s => (s.winner.id, provider s, s.award.plan, assess s)) ==
  some (2, some 800, b.entries, Phase.wait)
#guard (winC.map fun s => (s.winner.id, provider s, s.award.plan, assess s)) ==
  some (3, none, c.entries, Phase.noLP)

private def receipt (id owner amount : Nat) (kind : Source := .voluntary) : Receipt :=
  ⟨id, owner, kind, amount, true, true⟩

-- The beneficiary of a no-LP election may still claim all their COIN.
private def idle := winC.bind fun s => claim s 121 77
#guard (idle.map fun s => (s.award.claimed, s.coin, quote s)) == some (1000, 0, 0)
#guard (idle.bind fun s => credit s 122 (receipt 1 77 400000)).isNone
#guard (idle.bind fun s => fund s 77 77).isNone

-- Only the winning proposal's provider can contribute to this first position.
private def other := winA.bind fun s => claim s 121 11
private def privateClaim := other.bind fun s => claim s 122 77
private def smallDeposit := privateClaim.bind fun s => credit s 123 (receipt 1 77 100000)
private def privateLP := smallDeposit.bind fun s => fund s 77 77
#guard (other.map fun s => (s.award.claimed, s.coin)) == some (800, 0)
#guard (privateClaim.map fun s => (s.award.claimed, s.coin)) == some (1000, 200)
#guard (privateClaim.bind fun s => claim s 122 77).isNone
#guard (privateClaim.bind fun s => credit s 123 (receipt 1 77 300000 .settledSurplus)).isNone
#guard (privateClaim.bind fun s => credit s 123 (receipt 1 800 300000)).isNone
#guard ((privateClaim.bind fun s => credit s 123 (receipt 1 77 99999)).map assess) == some .wait
#guard ((privateClaim.bind fun s => credit s 123 (receipt 1 77 120000)).map assess) == some .spotOnly
#guard (smallDeposit.map assess) == some .spotOnly
#guard (smallDeposit.bind fun s => fund s 800 800).isNone
#guard (smallDeposit.bind fun s => fund s 77 800).isNone
#guard (privateLP.bind fun s => s.position) == some ⟨50, 100000⟩
#guard (privateLP.map unspent) == some ⟨150, 0⟩

-- Both decisions can take the same amount of quote and make different choices.
private def vault := winB.bind fun s => claim s 121 800
private def donation := vault.bind fun s => credit s 122 (receipt 1 800 120000)
private def budgeted := donation.bind fun s => credit s 124 (receipt 2 800 125000 .settledSurplus)
private def daoLP := budgeted.bind fun s => fund s 800 800

#guard (vault.map fun s => s.coin) == some 410
#guard ((winB.bind fun s => credit s 120 (receipt 1 800 240000)).map assess) == some .wait
#guard ((winB.bind fun s => expire s 128).map fun s => (s.coin, s.award.burned)) == some (0, 1000)
#guard (vault.bind fun s => credit s 120 (receipt 1 800 120000)).isNone
#guard (vault.bind fun s => credit s 122 (receipt 0 800 120000)).isNone
#guard (vault.bind fun s => credit s 122 (receipt 1 800 0)).isNone
#guard (vault.bind fun s => credit s 122 (receipt 1 800 120000 .principal)).isNone
#guard (vault.bind fun s => credit s 122 (receipt 1 800 120000 .pledged)).isNone
#guard (vault.bind fun s => credit s 122 (receipt 1 800 120000 .encumbered)).isNone
#guard (vault.bind fun s => credit s 122 (receipt 1 800 120000 .unrealized)).isNone
#guard (vault.bind fun s => credit s 122 { receipt 1 800 120000 with received := false }).isNone
#guard (vault.bind fun s => credit s 122 { receipt 1 800 120000 with spendable := false }).isNone
#guard (donation.map assess) == some .wait
#guard (donation.bind fun s => fund s 800 800).isNone
#guard (donation.bind fun s => credit s 123 (receipt 1 800 120000 .settledSurplus)).isNone
#guard (donation.bind fun s => credit s 123 (receipt 2 800 (2^64 - 120000))).isNone
#guard (budgeted.map fun s => (s.voluntary, s.surplus, quote s, assess s)) ==
  some (120000, 125000, 245000, Phase.reservesMet)
#guard (budgeted.bind fun s => credit s 125 (receipt 1 800 1)).isNone
#guard (budgeted.bind fun s => fund s 77 77).isNone
#guard (budgeted.bind fun s => fund s 800 77).isNone
#guard (daoLP.bind fun s => s.position) == some ⟨320, 240000⟩
#guard (daoLP.map unspent) == some ⟨90, 5000⟩
#guard (daoLP.map assess) == some .funded
#guard (daoLP.bind fun s => fund s 800 800).isNone
#guard (daoLP.bind fun s => credit s 125 (receipt 3 800 100000)).isNone
#guard ((daoLP.bind fun s => expire s 128).map fun s => (s.award.burned, unspent s)) ==
  some (590, ⟨90, 5000⟩)
#guard ((daoLP.bind fun s => claim s 126 22).bind fun s => fund s 800 800).isNone
#guard ((daoLP.bind fun s => claim s 126 22).map fun s => (s.award.claimed, unspent s)) ==
  some (1000, ⟨90, 5000⟩)

-- Reserve forecast and preflight differ. No duplication of already deployed LP.
private def exact : Observation := ⟨⟨220, 240000⟩, 7, 800, true, true, true⟩
private def check (o : Observation) := daoLP.map fun s => preflight s o
#guard (budgeted.map fun s => preflight s exact) == some false
#guard check exact == some true
#guard check { exact with stake := 6 } == some false
#guard check { exact with actual := ⟨219, 240000⟩ } == some false
#guard check { exact with actual := ⟨220, 239999⟩ } == some false
#guard check { exact with owner := 77 } == some false
#guard check { exact with matchingMarket := false } == some false
#guard check { exact with inSpotMode := false } == some false
#guard check { exact with matchingDraft := false } == some false
#guard (privateLP.map fun s => preflight s ⟨⟨50, 100000⟩, 3, 77, true, true, true⟩) == some false
#guard (privateLP.map fun s => preflight s ⟨⟨100, 200000⟩, 3, 77, true, true, true⟩) == some true

end DecisionGov.StrategyTests
