import DecisionGov.Accounting
import DecisionGov.Insurance

/-!
Arithmetic from aeyakovenko/percolator-meta@d1a147cc36d3302fc2115d77a8adae7b4fa87241,
subledger/src/lib.rs. This layer connects the decoded v16 long/short accounting
to the insurance share model. Inputs are authenticated externally. `none`
represents a rejected operation. No transaction, vote or CPI runs here.
-/
set_option autoImplicit false
namespace DecisionGov.Subledger
open Accounting

def max64 : Nat := 2^64 - 1
def u40Max : Nat := 2^40 - 1
def generationBase : Nat := 2^20

def encodeU40 (n : Nat) : Option (List UInt8) :=
  if n ≤ u40Max then some ((List.range 5).map fun i => (n / 256^i).toUInt8) else none

def decodeU40 : List UInt8 → Option Nat
  | [a,b,c,d,e] => some (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * (d.toNat + 256 * e.toNat))))
  | _ => none

/-- The same five bytes store either two 20-bit counters or a biased return slot. -/
inductive PositionField where
  | generation (encoded : Nat)
  | terminal (slot : Option Nat)
  deriving BEq, Repr

def encodePositionField : PositionField → Option (List UInt8)
  | .generation n => encodeU40 n
  | .terminal none => encodeU40 0
  | .terminal (some slot) => encodeU40 (slot + 1)

def decodePositionField (bytes : List UInt8) (terminal withdrawn : Bool) (principal : Nat) :
    Option PositionField := do
  let n ← decodeU40 bytes
  if terminal then
    guard (withdrawn && principal == 0)
    return .terminal (if n == 0 then none else some (n - 1))
  return .generation n

def terminalReturnSlot (now : Nat) := min now (u40Max - 1)

def shareGenerationParts (encoded : Nat) : Option (Nat × Nat) :=
  if encoded ≤ u40Max then some (encoded % generationBase, encoded / generationBase) else none

def encodeShareGeneration (reset scale : Nat) : Option Nat :=
  if reset < generationBase ∧ scale < generationBase then some (reset + scale * generationBase)
  else none

theorem generation_roundtrip {r s n : Nat} (h : encodeShareGeneration r s = some n) :
    shareGenerationParts n = some (r,s) := by
  unfold encodeShareGeneration at h
  split at h
  · cases h
    have limit : r + s * generationBase ≤ u40Max := by
      unfold u40Max generationBase at *
      omega
    rw [shareGenerationParts, ite_eq_left limit]
    unfold generationBase at *
    congr 2 <;> omega
  · contradiction

/-- Rust's narrow helper casts its quotient to u64. Payout validates the
    principal first so a reachable payout does not wrap. -/
def mulDivFloor (a b d : Nat) : Option Nat := do
  guard (a ≤ max64 ∧ b ≤ max64 ∧ 0 < d ∧ d ≤ max64)
  return (a * b / d) % (2^64)

/-- Exact mathematical result of the 128-step wide division. The product
    may require 256 bits. The quotient must still fit u128. -/
def wideMulDivRem (a b d : Nat) : Option (Nat × Nat) := do
  guard (a ≤ max128 ∧ b ≤ max128 ∧ 0 < d ∧ d ≤ max128)
  let product := a * b
  let q := product / d
  guard (q ≤ max128)
  return (q, product % d)

def wideMulDivFloor (a b d : Nat) : Option Nat := (wideMulDivRem a b d).map Prod.fst

def wideMulDivCeil (a b d : Nat) : Option Nat := do
  let (q, r) ← wideMulDivRem a b d
  let ceiling := q + if r == 0 then 0 else 1
  guard (ceiling ≤ max128)
  return ceiling

def insuranceDomainBalances (b : InsuranceAssetBalance) : Domains Nat :=
  ⟨b.domains.long.remaining, b.domains.short.remaining⟩

/-- Credit the smaller domain first. A tied odd atom goes to short. -/
def insuranceDepositDomainDelta (b : Domains Nat) (amount : Nat) : Domains Nat :=
  let gap := min (b.long - b.short + (b.short - b.long)) amount
  let half := balancedInsuranceDomains (amount - gap)
  if b.long ≤ b.short then ⟨gap + half.long, half.short⟩ else ⟨half.long, gap + half.short⟩

/-- Debit the larger domain first. A tied odd atom comes from long. -/
def insuranceWithdrawDomainDelta (b : Domains Nat) (amount : Nat) : Domains Nat :=
  let gap := min (b.long - b.short + (b.short - b.long)) amount
  let half := balancedInsuranceDomains (amount - gap)
  if b.long ≥ b.short then ⟨gap + half.short, half.long⟩ else ⟨half.short, gap + half.long⟩

theorem delta_conservation (b : Domains Nat) (n : Nat) :
    let d := insuranceDepositDomainDelta b n
    let w := insuranceWithdrawDomainDelta b n
    d.long + d.short = n ∧ w.long + w.short = n := by
  constructor
  · unfold insuranceDepositDomainDelta
    simp only [balancedInsuranceDomains]
    split <;> simp only <;> omega
  · unfold insuranceWithdrawDomainDelta
    simp only [balancedInsuranceDomains]
    split <;> simp only <;> omega

/-- Split the principal debit proportionally under impairment. Only yield
    follows the residual balances. Capacity clamps the desired long debit
    before the low-level planner computes the compensating redeposit. -/
def insuranceWithdrawalPlan (b : InsuranceAssetBalance) (payout : Nat) (principal : Domains Nat) :
    Option InsuranceWithdrawalPlan := do
  let d := insuranceDomainBalances b
  let total := principal.long + principal.short
  guard (0 < payout ∧ 0 < total ∧ total ≤ max128 ∧ d.long + d.short = b.remaining ∧
    b.remaining ≤ max128 ∧ payout ≤ b.remaining ∧ payout ≤ b.withdrawable)
  let lc := min b.withdrawable b.domains.long.withdrawable
  let rc := b.withdrawable - lc
  guard (rc ≤ b.domains.short.withdrawable)
  let ideal ← if payout ≤ total then wideMulDivFloor payout principal.long total else do
    let extra := payout - total
    let l := d.long - principal.long
    let r := d.short - principal.short
    guard (extra ≤ l + r)
    pure (principal.long + (← wideMulDivFloor extra l (l + r)))
  let lower := payout - rc
  let upper := min payout lc
  guard (lower ≤ upper)
  let debit := max lower (min ideal upper)
  guard (debit ≤ d.long ∧ payout - debit ≤ d.short)
  planInsuranceWithdrawalToDomains b payout ⟨d.long - debit, d.short - (payout - debit)⟩

inductive Venue where
  | resolved
  | live (balance : InsuranceAssetBalance) (exposed controlsTopUp : Bool)
  deriving Repr

/-- Routing part of process_insurance_withdraw_impl for an authenticated exit.
    A zero gross amount denotes no Percolator CPI. -/
def routeWithdrawal (venue : Venue) (requested owed : Nat) : Option InsuranceWithdrawalPlan := do
  guard (0 < requested ∧ requested ≤ max64 ∧ owed ≤ max64)
  if owed == 0 then return ⟨0, ⟨0, 0⟩⟩
  match venue with
  | .resolved => return ⟨owed, ⟨0, 0⟩⟩
  | .live balance exposed controlsTopUp =>
    guard (!exposed)
    let debit := insuranceWithdrawDomainDelta (insuranceDomainBalances balance) (min requested owed)
    let plan ← insuranceWithdrawalPlan balance owed debit
    guard (controlsTopUp || plan.redeposit == ⟨0, 0⟩)
    guard (plan.gross ≤ max64)
    return plan

structure Shares where
  generation : Nat
  shares : Nat
  deriving BEq, Repr

def insuranceVirtualShares (generation : Nat) : Option Nat := do
  let (_, scale) ← shareGenerationParts generation
  return Insurance.virtualShares scale

def beginFullyImpairedRecapitalization (pool : Shares) (outstanding pricedBalance : Nat) :
    Option Shares := do
  guard (pool.shares ≤ max128 ∧ outstanding ≤ max64 ∧ pricedBalance ≤ max64)
  if pricedBalance != 0 || pool.shares == 0 then return pool
  if outstanding == 0 then return { pool with shares := 0 }
  let (reset, _) ← shareGenerationParts pool.generation
  return ⟨← encodeShareGeneration (reset + 1) 0, 0⟩

def rescaleInsuranceShares (pool : Shares) : Option Shares := do
  let (reset, scale) ← shareGenerationParts pool.generation
  guard (1 < pool.shares ∧ pool.shares ≤ max128)
  return ⟨← encodeShareGeneration reset (scale + 1), (pool.shares + 1) / 2⟩

/-- Return the possibly rescaled pre-mint pool, minted shares and virtual
    offset. The caller supplies the already priced balance, so issue uses
    that balance directly without applying a second principal ceiling. -/
def mintInsuranceSharesWithCapacity (pool : Shares) (amount pricedBalance : Nat) :
    Option (Shares × Nat × Nat) := do
  guard (amount ≤ max64 ∧ pricedBalance ≤ max64 ∧ pool.shares ≤ max128)
  let (reset, scale) ← shareGenerationParts pool.generation
  let p : Insurance.Pool := { policy := .withSurplus, insurance := pricedBalance,
                              totalShares := pool.shares, generation := reset, scale }
  let issue ← Insurance.issue p amount
  let encoded ← encodeShareGeneration reset issue.scale
  return (⟨encoded, issue.supply⟩, issue.minted, Insurance.virtualShares issue.scale)

/-- The returned flag is false only for an earlier loss generation. A pure
    rescale can still round a tiny active holding down to zero. -/
def movePositionToCurrentShareGeneration (position : Shares) (current : Nat) :
    Option (Shares × Bool) := do
  let (oldReset, oldScale) ← shareGenerationParts position.generation
  let (reset, scale) ← shareGenerationParts current
  guard (position.shares ≤ max128 ∧
    (oldReset < reset ∨ (oldReset = reset ∧ oldScale ≤ scale)))
  let shift := scale - oldScale
  let shares := if oldReset < reset ∨ shift ≥ 128 then 0 else position.shares / (2^shift)
  return (⟨current, shares⟩, oldReset == reset)

def sharesToRetire (position : Shares) (current amount principal : Nat) : Option Nat := do
  guard (0 < amount ∧ amount ≤ principal ∧ principal ≤ max64)
  let (normalized, active) ← movePositionToCurrentShareGeneration position current
  if !active then return 0
  if amount == principal then return normalized.shares
  wideMulDivFloor normalized.shares amount principal

def payout (policy : Insurance.Policy) (balance outstanding principal : Nat) : Option Nat := do
  guard (0 < principal ∧ principal ≤ outstanding)
  let part ← mulDivFloor balance principal outstanding
  return if policy == .principal && balance ≥ outstanding then principal else part

def ownerClaimsCleared (policy : Insurance.Policy) (outstanding shares : Nat) : Bool :=
  outstanding == 0 && (policy == .withSurplus || shares == 0)

end DecisionGov.Subledger
