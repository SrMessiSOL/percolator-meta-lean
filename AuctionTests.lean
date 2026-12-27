import DecisionGov.Auction

/-! Integer auction checks against the upstream unit and chain examples, plus
small independent searches. No token transfers or SBF execution. -/
set_option autoImplicit false
namespace DecisionGov.AuctionTests
open Auction

private def max64 : Nat := 2^64 - 1
private def max128 : Nat := 2^128 - 1

#guard cmpBid 3 1 2 1 == .gt
#guard cmpBid 2 1 3 1 == .lt
#guard cmpBid 6 2 9 3 == .eq
#guard cmpBid max64 (max64-1) (max64-1) (max64-2) == .lt
#guard cmpRate 1000001 1000000 1000000 1000000 == .gt
#guard cmpRate max128 3 max128 4 == .gt
#guard cmpRate max128 max128 max64 max64 == .eq
#guard cmpRate max128 (max128-1) (max128-1) (max128-2) == .lt
#guard wideProduct max128 max128 == (max128-1, 1)
#guard wideProduct max128 2 == (1, max128-1)
#guard mulDivFloor 17 3 4 == some 12
#guard mulDivFloor max128 1 1 == some max128
#guard (mulDivFloor max128 2 2).isNone
#guard (mulDivFloor 1 1 0).isNone
#guard (mulDivFloor (max128+1) 0 1).isNone

#guard executableIntegerPair 0 3 0 4 4 == some none
#guard executableIntegerPair 1 3 0 4 4 == none
#guard executableIntegerPair 1 1 2 2 1 == some none
#guard executableIntegerPair 10 3 1 9 2 == some none
#guard executableIntegerPair 1 3 2 2 1 == some none
#guard executableIntegerPair 3 3 4 3 3 == some (some (2,2))
#guard executableIntegerPair 3 3 4 3 4 == some none
#guard executableIntegerPair max64 max64 max64 max64 max64 == some (some (max64,max64))
#guard executableIntegerPair max128 2 1 2 1 == none

#guard simplestIntervalFraction 11 24 227 480 == some ⟨6,13,some (5,11),some (1,2)⟩
#guard simplestIntervalFraction 2 3 2 3 == some ⟨2,3,some (1,2),some (1,1)⟩
#guard simplestIntervalFraction 5 3 2 1 == some ⟨2,1,some (1,1),none⟩
#guard simplestIntervalFraction 3 2 4 3 == none
#guard simplestIntervalFraction 1 0 2 1 == none
#guard simplestIntervalFraction 0 1 1 1 == none
#guard simplestIntervalFraction 1 2 3 (max64+1) == none
#guard considerLargerPair (some (3,4)) (some (4,4)) == some (4,4)
#guard considerLargerPair (some (3,4)) (some (5,3)) == some (3,4)

-- The two skipped-interior-lot examples from twap-program/tests/chain.rs.
#guard maxExecutableIntegerPair 20 11 24 227 480 == some (some (8,17))
#guard maxExecutableIntegerPair 10 3 4 11 14 == some (some (7,9))
#guard maxExecutableIntegerPair 0 1 1 1 1 == some none
#guard maxExecutableIntegerPair 1 0 1 1 1 == some none
#guard maxExecutableIntegerPair 1 1 0 1 1 == some none
#guard maxExecutableIntegerPair 4 3 4 6 8 == some (some (3,4))
#guard maxExecutableIntegerPair 2 3 4 6 8 == some none
#guard maxExecutableIntegerPair max128 max64 max64 max64 max64 == some (some (max64,max64))
#guard maxExecutableIntegerPair 1 1 1 (max64+1) 1 == none

/-- Directly examine every COIN amount. An ascending scan also selects
the highest numerator on tied quote amounts, since the floor is monotone. -/
private def exhaustivePair (remaining a b c d : Nat) : Option Pair := Id.run do
  let mut best := none
  for coin in [1:c+1] do
    let usd := coin * b / a
    if usd > 0 && usd ≤ remaining && usd ≤ d && coin*d ≤ usd*c then
      best := some (coin, usd)
  return best

private def simplestCheck (a b c d : Nat) : Bool := Id.run do
  let some f := simplestIntervalFraction a b c d | return false
  if f.den == 0 || f.num*b < a*f.den || f.num*d > c*f.den then return false
  for q in [1:f.den] do
    let smallest := (q*a + b - 1) / b
    if smallest*d ≤ c*q then return false
  if let some (p,q) := f.leftParent then
    if f.num*q != p*f.den + 1 then return false
  if let some (p,q) := f.rightParent then
    if p*f.den != f.num*q + 1 then return false
  return true

private def checkGrid (n budgets : Nat) : Bool := Id.run do
  for a in [1:n+1] do
    for b in [1:n+1] do
      for c in [1:n+1] do
        for d in [1:n+1] do
          if cmpRate a b c d != compare (a*d) (b*c) then return false
          if a*d > c*b then continue
          if !(simplestCheck a b c d) then return false
          for r in [1:budgets+1] do
            if maxExecutableIntegerPair r a b c d != some (exhaustivePair r a b c d) then
              return false
  return true

#guard checkGrid 8 16

/-- The complete all-small-inputs grid from the upstream Rust tests. -/
def fullGrid (_ : Unit) := checkGrid 16 32

end DecisionGov.AuctionTests

-- Plain lean checks the quick grid. lean --run AuctionTests.lean adds the full one.
def main : IO Unit := do
  unless DecisionGov.AuctionTests.fullGrid () do
    throw (IO.userError "integer auction grid mismatch")
  IO.println "PASS  33,184 ordered price intervals and 1,061,888 budget cases"
