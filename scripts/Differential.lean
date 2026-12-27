import DecisionGov.Controller
import DecisionGov.Accounting
import DecisionGov.MetaWire
import DecisionGov.Setup
import DecisionGov.Rewards
import DecisionGov.Twap
import DecisionGov.PoolMath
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

open Subledger PoolMath in
def main : IO Unit := do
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
