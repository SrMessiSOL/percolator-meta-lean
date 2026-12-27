import DecisionGov.Subledger

/-! Subledger account version checks and share accounting at d1a147c.
    All operations are on decoded unsigned integer amounts. A failed check
    represents rejection. The Solana error code is not part of this model. -/
set_option autoImplicit false
namespace DecisionGov.PoolMath
open Subledger Accounting

def supportedPoolSize (n : Nat) : Bool :=
  [96,160,192,208,216,240,256,264].contains n || n >= 272

def supportedPositionSize (n : Nat) : Bool := n == 96 || n == 104 || n >= 120

/-- The internal Rust helper requires both addends to be reduced. -/
def addMod (x y d : Nat) : Option (Nat × Nat) := do
  guard (x < d ∧ y < d ∧ d ≤ max128)
  return if x ≥ d - y then (x - (d-y), 1) else (x+y, 0)

def virtualShares : Nat := 1000000

def mintSharesWithVirtualOffset (amount total balance offset : Nat) : Option Nat := do
  guard (amount ≤ max64 ∧ balance ≤ max64)
  wideMulDivFloor amount (total + offset) (balance + 1)

def mintShares (amount total balance : Nat) : Option Nat :=
  mintSharesWithVirtualOffset amount total balance virtualShares

def redeemSharesWithVirtualOffset (shares balance total offset : Nat) : Option Nat := do
  guard (balance ≤ max64)
  let owed ← wideMulDivFloor shares (balance + 1) (total + offset)
  guard (owed ≤ max64)
  return owed

def redeemShares (shares balance total : Nat) : Option Nat :=
  redeemSharesWithVirtualOffset shares balance total virtualShares

def rateSafePoolShareBurnWithVirtualOffset
    (retired before after total offset : Nat) : Option Nat := do
  guard (retired ≤ total ∧ after ≤ before ∧ before ≤ max64)
  let minimum ← wideMulDivCeil (after + 1) (total + offset) (before + 1)
  guard (minimum ≤ total + offset)
  return min retired (total + offset - minimum)

def rateSafePoolShareBurn (retired before after total : Nat) : Option Nat :=
  rateSafePoolShareBurnWithVirtualOffset retired before after total virtualShares

def poolTotalSharesAfterExit (policy outstanding balance total burned : Nat) : Option Nat := do
  guard (policy ≤ 255 ∧ outstanding ≤ max64 ∧ balance ≤ max64 ∧ total ≤ max128 ∧ burned ≤ max128)
  if outstanding == 0 then
    match policy with
    | 0 => return 0
    | 1 => return balance * virtualShares
    | _ => none
  else
    guard (burned ≤ total)
    return total - burned

def requireBoundedShareRoundingWithVirtualOffset
    (amount minted total before offset : Nat) : Bool := Id.run do
  if minted == 0 then return false
  let some value := redeemSharesWithVirtualOffset minted (before + amount) (total + minted) offset
    | return false
  return value > 0 && amount - value ≤ 1

def requireBoundedShareRounding (amount minted total before : Nat) : Bool :=
  requireBoundedShareRoundingWithVirtualOffset amount minted total before virtualShares

theorem burn_le_retired {retired before after total offset burned : Nat}
    (h : rateSafePoolShareBurnWithVirtualOffset retired before after total offset = some burned) :
    burned ≤ retired := by
  unfold rateSafePoolShareBurnWithVirtualOffset at h
  simp [guard, bind, Option.bind, pure] at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  omega

end DecisionGov.PoolMath
