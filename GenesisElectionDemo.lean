import DecisionGov.Election
import DecisionGov.Genesis

/-!
Synthetic election. The winning authors choose the percentages. Voter IDs
and recipient IDs are separate. Neither a DAO vault nor a liquidity reserve
is mandatory. No account is created by this executable.
-/
open DecisionGov

private def unit6 : Nat := 1000000
private def supply : Nat := 1000000 * unit6
private def a : Distribution.Plan :=
  [⟨1, 600000 * unit6⟩, ⟨2, 250000 * unit6⟩, ⟨3, 150000 * unit6⟩]
private def b : Distribution.Plan := [⟨11, 500000 * unit6⟩, ⟨12, 500000 * unit6⟩]

private def elect : Option Election.State := do
  let s ← Election.start 100 10 30 50 supply
  let s ← Election.register s 100 81 81 7 a
  let s ← Election.register s 100 82 82 8 b
  let s ← Election.deposit s 100 11 (40000 * unit6)
  let s ← Election.deposit s 102 12 (25000 * unit6)
  let s ← Election.deposit s 109 13 (35000 * unit6)
  let s ← Election.back s 110 11 7 0 (40000 * unit6)
  let s ← Election.back s 120 12 7 0 (25000 * unit6)
  let s ← Election.back s 129 13 8 0 (35000 * unit6)
  guard (Election.trigger s 129 7).isNone
  guard (Election.trigger s 130 8).isNone
  Election.trigger s 130 7

private structure Outcome where
  recipients : List Nat
  finalState : Distribution.State
  lpReceived : Nat

private def settle (award : Distribution.State) (owners : List Nat) : Option Outcome := do
  let mut s := award
  let mut received := 0
  let mut paid := []
  for owner in owners do
    let t ← Distribution.claimTo s owner owner (s.sealedAt + paid.length)
    guard (t.claimed - s.claimed == Distribution.due owner s.remaining)
    if owner == 3 then received := t.claimed - s.claimed
    paid := owner :: paid
    s := t
  guard (Distribution.expire s (s.deadline - 1)).isNone
  let z ← Distribution.expire s s.deadline
  guard (z.claimed + z.burned == award.supply && z.remaining.isEmpty)
  return ⟨paid.reverse, z, received⟩

/-- The third recipient represents an optional DAO vault. Only received
    tokens count. The LP assumptions are the same as in GenesisDemo.lean. -/
private def checkLP (s : Election.State) (missed paid : Outcome) : Bool :=
  let plan : Genesis.Plan :=
    ⟨⟨10 * unit6, unit6⟩, 10000, ⟨50000 * unit6, 5000 * unit6, 100 * unit6⟩⟩
  let assess := fun (o : Outcome) (settled gift : Nat) =>
    let funds : Genesis.Balances :=
      { claimedCoin := o.lpReceived, settledQuote := settled * unit6,
        voluntaryQuote := gift * unit6, insurancePrincipal := Election.outstanding s }
    let evidence : Genesis.Evidence :=
      ⟨s.winner.isSome, o.lpReceived > 0, true, true, true, true, true, true, true⟩
    Genesis.assess plan funds evidence
  assess missed 10000 0 == .holdForAuthority &&
  assess paid 0 0 == .insufficientSpot &&
  assess paid 3000 0 == .spotOnly &&
  assess paid 3000 7000 == .canFund

private def entryJSON (e : Distribution.Entry) :=
  "{\"recipient\":" ++ toString e.recipient ++ ",\"amount\":" ++ toString e.amount ++ "}"

private def resultJSON (o : Outcome) :=
  "{\"claimed\":" ++ toString o.recipients ++ ",\"burn\":" ++ toString o.finalState.burned ++ "}"

def main : IO Unit := do
  let some s := elect | throw (IO.userError "election failed")
  let some award := s.award | throw (IO.userError "missing award")
  let some missed := settle award [1, 2] | throw (IO.userError "partial claims failed")
  let some paid := settle award [1, 2, 3] | throw (IO.userError "full claims failed")
  unless s.winner == some 7 && award.plan == a && award.deadline == 180 &&
      missed.finalState.burned == 150000 * unit6 && paid.finalState.burned == 0 &&
      checkLP s missed paid do throw (IO.userError "incorrect allocation or reserve assessment")
  let trace := "{\"supply\":" ++ toString award.supply ++ ",\"entries\":[" ++
    String.intercalate "," (award.plan.map entryJSON) ++ "],\"scenarios\":[" ++
    String.intercalate "," ([missed, paid].map resultJSON) ++ "]}\n"
  IO.FS.createDirAll "build"
  IO.FS.writeFile "build/genesis-trace.json" trace
  IO.println "Synthetic Genesis election. COIN and quote use six decimals."
  IO.println s!"PASS  principal {Election.outstanding s / unit6}, voted {Election.voted s / unit6}, support for 7 and 8 is {Election.support s 7 / unit6} and {Election.support s 8 / unit6}"
  IO.println s!"PASS  proposal 7 sealed {award.supply / unit6} COIN at {award.sealedAt}, exclusive deadline {award.deadline}"
  for o in [missed, paid] do
    IO.println s!"PASS  recipients {o.recipients}, claimed {o.finalState.claimed / unit6}, burned {o.finalState.burned / unit6} COIN"
  IO.println "PASS  no LP claim blocks funding. With the claim, 0 USDC cannot seed spot, 3000 supports spot only, 3000 plus 7000 received reaches the example reserve floor."
