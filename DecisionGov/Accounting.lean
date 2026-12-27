import Init

/-!
Decoded v16 accounting from aeyakovenko/percolator-meta@d1a147cc36d3302fc2115d77a8adae7b4fa87241,
percolator-accounting/src/lib.rs. Callers authenticate market and portfolio
accounts, validate offsets and decode integer widths before using these views.
`none` means invalid accounting or an impossible plan. The planner performs
no transfers. `scale` is the positive BOUND_SCALE of the pinned engine.
-/
set_option autoImplicit false
namespace DecisionGov.Accounting

def max128 : Nat := 2^128 - 1

structure Domains (α : Type) where
  long : α
  short : α
  deriving BEq, DecidableEq, Repr

def balancedInsuranceDomains (total : Nat) : Domains Nat :=
  ⟨total / 2, total - total / 2⟩

theorem balanced_split (total : Nat) :
    let d := balancedInsuranceDomains total
    d.long + d.short = total ∧ d.long ≤ d.short ∧ d.short ≤ d.long + 1 := by
  simp only [balancedInsuranceDomains]
  omega

structure InsuranceLedger where
  budget : Nat
  spent : Nat
  reservedNum : Nat
  deriving Repr, BEq

structure InsuranceDomainBalance where
  remaining : Nat
  withdrawable : Nat
  deriving Repr, BEq

structure InsuranceAssetBalance where
  domains : Domains InsuranceDomainBalance
  remaining : Nat
  withdrawable : Nat
  deriving Repr, BEq

private def readDomain (scale available : Nat) (d : InsuranceLedger) :
    Option InsuranceDomainBalance := do
  guard (d.spent ≤ d.budget ∧ d.budget ≤ max128 ∧ d.reservedNum ≤ max128)
  let remaining := d.budget - d.spent
  let reserved := d.reservedNum / scale + if d.reservedNum % scale == 0 then 0 else 1
  guard (reserved ≤ max128)
  return ⟨remaining, min (remaining - reserved) available⟩

/-- The source caps both domains individually and their sum by global capacity.
    Available insurance and reserved domain credit use saturating subtraction. -/
def readAssetInsuranceBalance (scale insurance vault globallyReserved : Nat)
    (d : Domains InsuranceLedger) : Option InsuranceAssetBalance := do
  guard (0 < scale ∧ scale ≤ max128 ∧ insurance ≤ max128 ∧ vault ≤ max128 ∧ globallyReserved ≤ max128)
  let available := min (insurance - globallyReserved) vault
  let l ← readDomain scale available d.long
  let r ← readDomain scale available d.short
  let balance := l.remaining + r.remaining
  let capacity := l.withdrawable + r.withdrawable
  guard (balance ≤ max128 ∧ capacity ≤ max128)
  return ⟨⟨l, r⟩, min balance insurance, min capacity available⟩

structure BackingDomainBalance where
  principal : Nat
  earnings : Nat
  deriving Repr, BEq

/-- fresh_unliened_backing_num must be integral in atoms. Earnings are already atoms. -/
def readAssetBackingBalances (scale : Nat) (principalNum earnings : Domains Nat) :
    Option (Domains BackingDomainBalance) := do
  guard (0 < scale ∧ scale ≤ max128)
  let bucket := fun n e => do
    guard (n ≤ max128 ∧ e ≤ max128 ∧ n % scale = 0)
    pure (⟨n / scale, e⟩ : BackingDomainBalance)
  return ⟨← bucket principalNum.long earnings.long, ← bucket principalNum.short earnings.short⟩

structure InsuranceWithdrawalPlan where
  gross : Nat
  redeposit : Domains Nat
  deriving Repr, BEq

private def planCandidate (b : InsuranceAssetBalance) (payout : Nat) (target : Domains Nat) :
    Option InsuranceWithdrawalPlan := do
  let l := b.domains.long
  let r := b.domains.short
  guard (l.remaining + r.remaining = b.remaining ∧ b.remaining ≤ max128 ∧
    target.long + target.short ≤ max128 ∧ b.withdrawable ≤ max128 ∧
    l.withdrawable ≤ max128 ∧ r.withdrawable ≤ max128 ∧
    payout ≤ b.remaining ∧ payout ≤ b.withdrawable ∧
    target.long + target.short = b.remaining - payout)
  let lc := min b.withdrawable l.withdrawable
  let rc := b.withdrawable - lc
  guard (rc ≤ r.withdrawable ∧ lc ≤ l.remaining ∧ rc ≤ r.remaining)
  let lf := l.remaining - lc
  let rf := r.remaining - rc
  guard (lf ≤ target.long ∧ rf ≤ target.short)
  if target.short ≥ r.remaining then
    guard (target.long ≤ l.remaining ∧ l.remaining - target.long ≤ lc)
    return ⟨l.remaining - target.long, ⟨0, target.short - r.remaining⟩⟩
  else
    let debit := r.remaining - target.short
    guard (debit ≤ rc ∧ lc + debit ≤ max128)
    return ⟨lc + debit, ⟨target.long - lf, 0⟩⟩

/-- Replay one gross debit in wrapper order, then add the two top-ups.
    The checked subtractions require the gross to cover every redeposit. -/
def settles (b : InsuranceAssetBalance) (payout : Nat) (target : Domains Nat)
    (p : InsuranceWithdrawalPlan) : Bool :=
  let lc := min b.withdrawable b.domains.long.withdrawable
  let dl := min p.gross lc
  let dr := p.gross - dl
  let l := b.domains.long.remaining
  let r := b.domains.short.remaining
  decide (p.gross ≤ b.withdrawable ∧ dr ≤ b.withdrawable - lc ∧
    dl ≤ l ∧ dr ≤ r ∧ l - dl + p.redeposit.long = target.long ∧
    r - dr + p.redeposit.short = target.short ∧
    payout + (p.redeposit.long + p.redeposit.short) = p.gross)

def planInsuranceWithdrawalToDomains (b : InsuranceAssetBalance) (payout : Nat)
    (target : Domains Nat) : Option InsuranceWithdrawalPlan :=
  match planCandidate b payout target with
  | none => none
  | some p => if settles b payout target p then some p else none

theorem plan_conserved {b : InsuranceAssetBalance} {payout : Nat} {target : Domains Nat}
    {p : InsuranceWithdrawalPlan} (h : planInsuranceWithdrawalToDomains b payout target = some p) :
    p.gross ≤ b.withdrawable ∧ payout + (p.redeposit.long + p.redeposit.short) = p.gross := by
  unfold planInsuranceWithdrawalToDomains at h
  split at h
  · contradiction
  · split at h
    · rename_i ok
      cases h
      unfold settles at ok
      have s := of_decide_eq_true ok
      exact ⟨s.1, s.2.2.2.2.2.2⟩
    · contradiction

/-- A zero stale period disables this transition. A lagging clock cannot
    override a later market slot. The separate force-close delay is unused. -/
def permissionlessResolutionMatured (stale lastGood marketSlot clockSlot : Nat) : Bool :=
  stale != 0 && decide (stale ≤ max clockSlot marketSlot - lastGood)

def marketSlotCounts (configured capacity : Nat) : Option (Nat × Nat) :=
  if 0 < configured ∧ configured ≤ capacity ∧ capacity < 2^32 then some (configured, capacity)
  else none

def validateAsset (configured capacity index : Nat) : Bool :=
  (marketSlotCounts configured capacity).isSome && decide (index < configured ∧ index < capacity)

def allSecondaryAssetsRetired (configured capacity free : Nat) : Option Bool := do
  let (count, _) ← marketSlotCounts configured capacity
  guard (free < 2^16 ∧ free ≤ count - 1)
  return free == count - 1

def marketIsResolvedAndEmpty (mode capital portfolios : Nat) : Bool :=
  mode == 1 && capital == 0 && portfolios == 0

def marketIsLive (mode : Nat) : Option Bool :=
  if mode > 1 then none else some (mode == 0)

structure SideState where
  effectiveOI : Nat := 0
  bNum : Nat := 0
  bEpochStartNum : Nat := 0
  lossWeight : Nat := 0
  socialLossRemainderNum : Nat := 0
  socialLossDustNum : Nat := 0
  unallocatedLoss : Nat := 0
  storedPositions : Nat := 0
  staleAccounts : Nat := 0
  mode : Nat := 0
  pendingLossBarrier : Nat := 0
  deriving Repr, BEq

def assetHasPositionOrLossState (s : Domains SideState) : Bool :=
  s.long != {} || s.short != {}

structure RewardCounters where
  crystallized : Nat
  spent : Nat
  received : Nat
  fundingPaid : Domains Nat
  fundingReceived : Domains Nat
  deriving Repr, BEq

def hasRewardTelemetry (r : RewardCounters) : Bool :=
  r.crystallized != 0 || r.spent != 0 || r.received != 0 ||
    r.fundingPaid.long != 0 || r.fundingPaid.short != 0

/-- The old zero portfolio ID is only valid during terminal cleanup. -/
def validPortfolioProvenance (account recorded owner recordedOwner market id version layout : Nat)
    (cleanup : Bool) : Bool :=
  account == recorded && owner == recordedOwner && owner != 0 && market != 0 &&
    (id != 0 || cleanup) && version == 1 && layout == 17

end DecisionGov.Accounting
