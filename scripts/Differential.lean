import DecisionGov.Controller
import DecisionGov.Accounting
import DecisionGov.MetaWire
import DecisionGov.Setup
import DecisionGov.Rewards
import DecisionGov.Twap
import DecisionGov.BidBook
import DecisionGov.PoolMath
import DecisionGov.SubledgerWire
import DecisionGov.Auction
import DecisionGov.BookWire
open DecisionGov

private def opt (x : Option Nat) : String := x.map toString |>.getD "-"

private def pair : Option (Nat × Nat) → String
  | none => "-"
  | some (x,y) => s!"{x},{y}"

private def ord : Ordering → String
  | .lt => "Less"
  | .eq => "Equal"
  | .gt => "Greater"

namespace InsuranceCases
open Subledger SubledgerWire Accounting

private def bytes (d : ByteArray) := String.intercalate "," (d.data.toList.map toString)
private def seeds (xs : List ByteArray) := String.intercalate "/" (xs.map bytes)
private def key (i : Nat) := i * ((2^256 - 1) / 255)
private def fill (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

private def decodedPool (d : ByteArray) : String := Id.run do
  let some p := Pool.deserialize d | return "-"
  let some data := p.serialize (fill 272 0) | return "serialization failure"
  return s!"{p.isInsurance} {p.ownerClaimsCleared} {bytes data}"

private def decodedPosition (d : ByteArray) : String := Id.run do
  let some p := Position.deserialize d | return "-"
  let some data := p.serialize (fill 120 0) | return "serialization failure"
  return bytes data

private def readResult : Option (Nat × ByteArray) → String
  | none => "-"
  | some (v,rest) => s!"{v}:{bytes rest}"

private def samplePool (generation supply principal policy : Nat) : Pool := {
  mint := key 1, assetId := 0x0102030405060708, vault := key 2
  outstandingPrincipal := principal, policy, domain := 1, bump := 251
  shareGeneration := generation, marketSlab := key 3, percolatorProgram := key 4
  voteAuthority := key 5, totalShares := supply, coinMint := key 6
  depositDeadlineSlot := 90001, depositWindowSlots := 89000
  depositStartSlot := 1001, bootstrapDelaySlots := 123456 }

private def wireTests : IO Unit := do
  for policy in [:2] do
    for (principal,supply) in [(0,0), (0,1), (9,max128)] do
      let p := samplePool u40Max supply principal policy
      let b := PoolSeedBytes.new p
      IO.println (seeds (poolSeedsFull p))
      for v in [PoolSeedVersion.base,.market,.coin,.policyDomain,.window,.start,.bootstrap] do
        IO.println (seeds (b.signerSeeds p v))
      for n in [95,96,97,160,192,208,216,240,256,264,271,272,283] do
        let blank := fill n 0xa5
        let raw := p.serialize blank
        IO.println s!"{(raw.map bytes).getD "-"} {decodedPool (raw.getD blank)}"
  let p := samplePool 7 255 8 1
  let some raw := p.serialize (fill 272 0) | throw (IO.userError "pool setup")
  for offset in [0,88,90] do IO.println (decodedPool (raw.set! offset 2))
  let q : Position := {pool := key 7, owner := key 8, principal := 0x1020304050607080,
                        withdrawnAmount := 57, startSlot := 5001, voteLocked := true,
                        shareGeneration := 7, shares := 1}
  IO.println (seeds (positionSeeds q.pool q.owner))
  let snapshot := (MetaWire.le q.principal 8 ++ MetaWire.le q.startSlot 8).push 99
  for n in [:18] do
    let d := snapshot.extract 0 n
    IO.println s!"{readResult (readU8 d)} {readResult (readU64 d)} {requireFullExitSnapshot d q}"
  for off in [0,8] do
    let d := snapshot.extract 0 16
    IO.println (requireFullExitSnapshot (d.set! off (d[off]! ^^^ 1)) q)
  for (mode,slot) in [(0,none),(1,none),(2,some 0),(3,some (u40Max-1)),(4,some u40Max),(5,some 7)] do
    let pos := {q with shareGeneration := u40Max, shares := max128}
    let pos := if mode == 0 then pos else
      {pos with principal := 0, withdrawn := true, terminalReturned := mode != 5, terminalReturnSlot := slot}
    for n in [95,96,97,104,105,119,120,136] do
      match pos.serialize (fill n 0xa5) with
      | none => IO.println "-"
      | some d => IO.println s!"{bytes d} {decodedPosition d}"
  let some raw := q.serialize (fill 120 0) | throw (IO.userError "position setup")
  for off in [0,88,97,98,99] do
    IO.println (decodedPosition (if off == 99 then raw.set! 98 1 else raw.set! off 2))

private def plan : Option InsuranceWithdrawalPlan → String
  | none => "-"
  | some p => s!"{p.gross},{p.redeposit.long},{p.redeposit.short}"

private def domainTests : IO Unit := do
  for (l,r,lc,rc,total,cap) in [
      (0,0,0,0,0,0), (2,3,2,3,5,5), (3,2,3,2,5,5), (5,5,5,5,10,10),
      (5,5,2,4,10,6), (5,5,5,5,10,3), (5,5,0,4,10,4), (0,7,0,7,7,7),
      (5,5,0,0,10,1), (5,5,6,4,10,10), (7,0,7,0,6,6), (max128,1,1,1,max128,2),
      (max128-5,5,max128-5,5,max128,max128), (2^100,2^100,2^100,2^100,2^101,2^101)] do
    let b : InsuranceAssetBalance := ⟨⟨⟨l,lc⟩,⟨r,rc⟩⟩,total,cap⟩
    let d := insuranceDomainBalances b
    for amount in [0,1,2,3,5,9,Subledger.max64] do
      let up := insuranceDepositDomainDelta d amount
      let down := insuranceWithdrawDomainDelta d amount
      IO.println s!"{d.long},{d.short} {up.long},{up.short} {down.long},{down.short}"
    for paid in [0,1,2,4,5,7,10,2^100,max128] do
      for (a,c) in [(0,0),(0,1),(1,0),(2,1),(3,4),(0,5),(5,0),(l,r),(max128,1)] do
        let high := insuranceWithdrawalPlan b paid ⟨a,c⟩
        let low := planInsuranceWithdrawalToDomains b paid ⟨a,c⟩
        IO.println s!"{plan high} {plan low}"

private def shareState (p : Shares) := s!"{p.generation},{p.shares}"

private def generationTests : IO Unit := do
  let gens := [0,1,2^20-1,2^20,19*2^20,20*2^20,127*2^20,128*2^20,u40Max,2^40]
  for generation in gens do
    for supply in [0,1,2,3,2^64,2^127,max128] do
      let p : Shares := ⟨generation,supply⟩
      for (amount,balance) in [(0,0),(1,0),(1,1),(2,5),(7,1),(Subledger.max64,0),
                                  (Subledger.max64,Subledger.max64)] do
        let recap := (beginFullyImpairedRecapitalization p amount balance).map shareState
        let scale := (rescaleInsuranceShares p).map shareState
        let mint := (mintInsuranceSharesWithCapacity p amount balance).map fun (q,m,v) =>
          s!"{shareState q},{m},{v}"
        IO.println s!"{recap.getD "-"} {scale.getD "-"} {mint.getD "-"}"
      for current in gens do
        let state := (movePositionToCurrentShareGeneration p current).map fun (q,active) =>
          s!"{shareState q},{active}"
        IO.println (state.getD "-")

def run : IO Unit := do
  wireTests
  domainTests
  generationTests

end InsuranceCases

namespace SurplusCases
open Twap

private def display {α : Type} (f : α → String) (x : Option α) := (x.map f).getD "-"

private def pool := display fun (p : Market0Insurance) =>
  let s := p.snapshot
  s!"{s.recoveredValue},{s.outstandingPrincipal},{p.retainedSurplusFloor},{p.bps},{p.surplus},{opt p.expectedFloor},{opt p.withdrawableSurplus}"

private def window := display fun (s : Schedule) =>
  s!"{s.startSlot},{s.endSlot},{s.totalBudget},{s.width},{s.count},{s.bps}"

private def bid (b : Bid) := s!"{b.bidder},{b.coin},{b.usdc},{b.filled},{b.burned}"
private def book (xs : List Bid) := String.intercalate "/" (xs.map bid)

private def fills (plan : Plan) :=
  let trades := String.intercalate "/" (plan.fills.map fun f => s!"{f.bidder},{f.usdc},{f.coin}")
  s!"{plan.pull},{plan.burned}:{trades}"

private def exercise (initial : State) (insurance : Market0Insurance) (orders : List Bid) : IO Unit := do
  let mut s := initial
  let mut p := insurance
  let mut bids := orders
  for slot in [0,10,11,12,12,14,16,100,maxSlot] do
    let released := s.schedule.budgetReleasedBy slot
    let target := s.schedule.nextIntervalTargetAfter s.pulled
    let next := s.nextReleasableBudgetBy slot
    let budget := s.executableBudget p bids slot
    let plan := display (fun x : Plan => s!"{fills x}:{book x.bids}") (s.planExecution p bids slot)
    let result := s.execute p bids slot
    if let some x := result then
      s := x.next
      p := x.insurance
      bids := x.plan.bids
    let status := display (fun x : Execution => fills x.plan) result
    IO.println s!"{opt released} {opt target} {opt next} {opt budget} {plan} {status} {s.pulled},{s.burned} {pool (some p)} {book bids}"

private def insuranceTests : IO Unit := do
  for (balance,principal) in [(0,0),(0,10),(1,10),(10,10),(19,10),(1001,0),(maxAmount,1)] do
    let value : Market0Surplus := ⟨balance,principal⟩
    let some base := Market0Insurance.new balance principal | throw (IO.userError "base")
    for bps in [0,1,5000,8000,10000,10001,65535] do
      let changed := base.setSurplusBuyBurnBps bps
      let current := Market0Insurance.new balance principal bps
      IO.println (String.intercalate " " [toString value.surplus, opt value.buyBurnBudget,
        opt (value.buyBurnBudgetAtBps bps), opt value.retainedSurplus, opt (value.retainedSurplusAtBps bps),
        pool (some base), pool current, pool changed, toString (Market0Insurance.new 0 0 bps).isSome])
      let some p := current | continue
      for amount in [0,1,2,7,10,11,31,1000,maxAmount] do
        let loss := p.recordLoss amount
        let recovery := loss.bind (·.recordProfit 11)
        let profit := p.recordProfit amount
        let pulled := profit.bind (·.pullSurplus 1)
        IO.println s!"{pool loss} {pool recovery} {pool profit} {pool pulled}"
  for bps in [0,8000,10000] do
    let some base := Market0Insurance.new 100 80 bps | throw (IO.userError "schedule setup")
    let some p := (base.recordLoss 91).bind (·.recordProfit 198) | throw (IO.userError "recovery")
    for (start,width,count) in [(0,1,0),(1,1,1),(10,0,10),(10,10,20),(0,600,150),
                                  (0,1,151),(maxSlot,1,1),(1,maxSlot,2)] do
      IO.println (String.intercalate " " [
        window (Schedule.new start count p), window (Schedule.new start count p bps),
        window (Schedule.market0Default start p), window (Schedule.market0Default start p bps),
        window (Schedule.newInterval start width count p), window (Schedule.newInterval start width count p bps),
        toString (Schedule.newInterval 0 1 count p bps).isSome])

def run : IO Unit := do
  insuranceTests
  let orders : List Bid := [⟨0,1,1,0,0⟩,⟨1,15,5,0,0⟩,⟨2,21,7,0,0⟩,⟨3,4,40,0,0⟩,
    ⟨4,12,7,2,1⟩,⟨5,17,19,7,17⟩,⟨6,1,1,2,0⟩,⟨7,11,13,1,12⟩,⟨8,0,1,0,0⟩,
    ⟨9,1,0,0,0⟩,⟨10,maxAmount,3,0,0⟩]
  for b in orders do
    let created := display bid (Bid.new b.bidder b.coin b.usdc)
    for amount in [0,1,2,3,5,7,40,maxAmount] do
      IO.println s!"{created} {created} {opt b.remainingUsdc} {opt b.remainingCoin} {opt (b.coinForFill amount)} {b.rankable} {BidBook.validateFreshBid b}"
  let some first := orders[1]? | throw (IO.userError "bid setup")
  for bids in [orders, [], List.replicate 64 first, List.replicate 65 first,
                 [⟨1,maxAmount,1,0,0⟩,first]] do
    IO.println (display (fun xs : List Nat => String.intercalate "," (xs.map toString)) (Bid.topBidIndices bids))
    for gain in [0,3,101] do
      let some base := Market0Insurance.new 113 100 | throw (IO.userError "hand-off")
      let some p := (if gain == 0 then some base else base.recordProfit gain) | throw (IO.userError "profit")
      let some schedule := Schedule.newInterval 10 2 3 p | throw (IO.userError "intervals")
      exercise (State.new schedule) p bids
      let some impaired := p.recordLoss 113 | throw (IO.userError "loss")
      exercise (State.new schedule) impaired bids

end SurplusCases

open Subledger PoolMath in
def main : IO Unit := do
  InsuranceCases.run
  SurplusCases.run
  let mut book : ByteArray := ⟨Array.replicate 5996 90⟩
  for i in [:32] do
    let off := BookWire.slotOff i
    for v in ([0,1,255,2^64-1,2^64,2^127,2^128-1] : List Nat) do
      let some updated := BookWire.bookWrU128 book (off+98) v | throw (IO.userError "write")
      book := updated
      let some key := BookWire.bookRdKey book (off+96) | throw (IO.userError "key")
      let full := opt (BookWire.bookRdU128 book (off+98))
      let high := opt (BookWire.bookRdU64 book (off+106))
      let rawKey := String.intercalate "," (key.data.toList.map toString)
      IO.println s!"{off} {full} {high} {opt (BookWire.asU64 v)} {rawKey}"
  for a in ([1,2,3,7,123456789,2^62,2^64-1] : List Nat) do
    for b in ([1,2,3,7,2^63,2^64-1] : List Nat) do
      IO.println (opt (BookWire.gcdU64 a.toUInt64 b.toUInt64))
  for t in [:256] do IO.println (Controller.adminTagAllowed t.toUInt8)
  for n in [:301] do IO.println s!"{supportedPoolSize n} {supportedPositionSize n}"
  for a in ([0,1,2,19,20,2^20-1,2^20,2^39,2^40-1,2^40,2^64-1] : List Nat) do
    let bytes := encodeU40 a
    let raw := bytes.getD [0,0,0,0,0]
    let encoded := String.intercalate "," (raw.map toString)
    IO.println s!"{bytes.isSome} {encoded} {opt (decodeU40 raw)} {pair (shareGenerationParts a)} {opt (insuranceVirtualShares a)}"
    for b in ([0,1,3,2^19,2^20,2^63,2^64,2^127,2^128-1] : List Nat) do
      let s := b % (2^64)
      let v := if s == 0 then 0 else 1000000
      IO.println s!"{opt (encodeShareGeneration a s)} {opt (mintShares a b s)} {opt (mintSharesWithVirtualOffset a b s v)} {opt (redeemShares a s b)} {opt (redeemSharesWithVirtualOffset a s b v)}"
      IO.println s!"{opt (rateSafePoolShareBurn a s a b)} {opt (rateSafePoolShareBurnWithVirtualOffset a s a b v)} {requireBoundedShareRounding a a b s} {requireBoundedShareRoundingWithVirtualOffset a a b s v}"
      for pol in [:2] do
        let policy := if pol == 0 then Insurance.Policy.principal else .withSurplus
        IO.println s!"{opt (payout policy s a (s/2))} {opt (poolTotalSharesAfterExit pol a s b a)}"
      for d in ([0,1,2,37,2^63,2^127,2^128-1] : List Nat) do
        let carry := if d == 0 then none else addMod (a%d) (b%d) d
        let y := d % (2^64)
        IO.println s!"{pair carry} {opt (mulDivFloor a s y)} {pair (wideMulDivRem a b d)} {opt (wideMulDivFloor a b d)} {opt (wideMulDivCeil a b d)}"
        IO.println s!"{ord (Auction.cmpBid a s y a)} {ord (Auction.cmpRate a b d a)} {pair (some (Auction.wideProduct b d))} {opt (Auction.mulDivFloor a b d)}"
        let reversed := Twap.Bid.applyReversal .lt (b % 2 == 0)
        let fraction := (Twap.Bid.compareFraction a b d a).map ord
        let quality := (Twap.Bid.compareBidQuality (a,b) (d,a)).map ord
        IO.println s!"{ord reversed} {fraction.getD "-"} {quality.getD "-"}"
  let values : List Nat := [0,1,2,3,7,8,9999,10000,42000000,2^63,2^64-1]
  for a in values do
    IO.println s!"{MetaWire.voteWeight a.toUInt64} {MetaWire.entryOffset a.toUInt32} {Rewards.floorLog2 a} {Twap.floorLog2 a.toUInt64}"
    for d in [:20] do
      if let some amount := Setup.rawSupply a.toUInt64 d.toUInt8 then IO.println amount
    for b in ([0,1,3,10000,2^64-1,2^127,2^128-1] : List Nat) do
      let split := Accounting.balancedInsuranceDomains b
      IO.println s!"{split.long} {split.short} {opt (Twap.logTimeWeight a.toUInt64 b)}"
      for c in ([0,1,2,10000,2^127,2^128-1] : List Nat) do
        IO.println s!"{Rewards.pointsToAmount a b c} {Rewards.traderLiveCap b c a (b/2)} {opt (Twap.mulDivFloor a b c)}"
