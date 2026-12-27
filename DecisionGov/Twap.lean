import Init

/-!
Arithmetic of aeyakovenko/percolator-meta@d1a147cc36d3302fc2115d77a8adae7b4fa87241,
twap/src/{defaults,math,surplus}.rs. These are the Rust host library's
defaults and per-bid fills. The separate twap-program auction has other rules.
No custody, authentication, PDA derivation, bid placement or token transfer is
modeled. A bidder is a decoded 256-bit key. Option.none represents refusal,
without distinguishing Rust error variants. Amounts are raw u128 atoms and
slots are u64. The schedule and insurance constructors check those widths.
-/
set_option autoImplicit false
namespace DecisionGov.Twap

def defaultStableBaseSymbol := "USDC"
def defaultMarket0BaseSymbol := "BTC"
def defaultMarket0QuoteSymbol := defaultStableBaseSymbol
def usdcDecimals := 6
def usdcAtomsPerUsdc := 1_000_000
def defaultPermissionlessMarketCreationFeeUsdc := 1_000
def defaultPermissionlessMarketCreationFeeUsdcAtoms :=
  defaultPermissionlessMarketCreationFeeUsdc * usdcAtomsPerUsdc
def defaultMaxLeverage := 20
def defaultInitialMarginBps := 10_000 / defaultMaxLeverage
def defaultMaxAccrualDtSlots := 20
def defaultSlotsPerSecond := 2
def defaultSecondsPerDay := 86_400
def defaultGenesisDays := 90
def defaultGenesisPeriodSlots := defaultGenesisDays * defaultSecondsPerDay * defaultSlotsPerSecond
def solanaUsdcMint := "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"

structure MarketPair where
  base : String
  quote : String
  deriving Repr, BEq

structure DefaultMarketRiskConfig where
  maxLeverage : Nat
  initialMarginBps : Nat
  maxAccrualDtSlots : Nat
  deriving Repr, BEq

def defaultMarket0Pair : MarketPair := ⟨defaultMarket0BaseSymbol, defaultMarket0QuoteSymbol⟩
def defaultMarketRiskConfig : DefaultMarketRiskConfig :=
  ⟨defaultMaxLeverage, defaultInitialMarginBps, defaultMaxAccrualDtSlots⟩

def maxAmount : Nat := 2^128 - 1
def maxSlot : Nat := 2^64 - 1
def floorLog2 (value : UInt64) : Nat := value.toNat.log2

/-- The u128 product must fit even when the quotient would be small. -/
def mulDivFloor (a b denom : Nat) : Option Nat :=
  if a ≤ maxAmount ∧ b ≤ maxAmount ∧ 0 < denom ∧ denom ≤ maxAmount ∧ a * b ≤ maxAmount then
    some (a * b / denom)
  else none

def logTimeWeight (slots : UInt64) (amount : Nat) : Option Nat :=
  mulDivFloor amount (floorLog2 slots) 1

def buyBurnBps := 8_000
def bpsDenominator := 10_000
def retainBps := bpsDenominator - buyBurnBps
def targetSlotsPerSecond := 2
def intervalSeconds := 5 * 60
def intervalSlots := intervalSeconds * targetSlotsPerSecond
def intervalCount := 150
def totalSlots := intervalSlots * intervalCount
def maxBids := 64

structure Market0Surplus where
  recoveredValue : Nat
  outstandingPrincipal : Nat
  deriving Repr, BEq

namespace Market0Surplus

def surplus (s : Market0Surplus) := s.recoveredValue - s.outstandingPrincipal

def buyBurnBudgetAtBps (s : Market0Surplus) (bps : Nat) : Option Nat :=
  if s.recoveredValue ≤ maxAmount ∧ s.outstandingPrincipal ≤ maxAmount ∧ bps ≤ bpsDenominator
  then mulDivFloor s.surplus bps bpsDenominator else none

def buyBurnBudget (s : Market0Surplus) := s.buyBurnBudgetAtBps buyBurnBps

def retainedSurplusAtBps (s : Market0Surplus) (bps : Nat) : Option Nat := do
  let amount ← s.buyBurnBudgetAtBps bps
  guard (amount ≤ s.surplus)
  return s.surplus - amount

def retainedSurplus (s : Market0Surplus) := s.retainedSurplusAtBps buyBurnBps

theorem budget_le_surplus {s : Market0Surplus} {bps amount : Nat}
    (ok : s.buyBurnBudgetAtBps bps = some amount) : amount ≤ s.surplus := by
  unfold buyBurnBudgetAtBps at ok
  split at ok
  · rename_i valid
    unfold mulDivFloor at ok
    split at ok
    · cases ok
      apply Nat.le_of_lt_succ
      have hp : 0 < bpsDenominator := by decide
      apply (Nat.div_lt_iff_lt_mul hp).2
      rw [Nat.succ_mul]
      have h := Nat.mul_le_mul_left s.surplus valid.2.2
      omega
    · contradiction
  · contradiction

end Market0Surplus

structure Market0Insurance where
  balance : Nat
  reservedPrincipal : Nat
  retainedSurplusFloor : Nat
  bps : Nat
  deriving Repr, BEq

namespace Market0Insurance

/-- Protect the entire pre-existing surplus at handoff. -/
def new (balance reservedPrincipal : Nat) (bps := buyBurnBps) : Option Market0Insurance :=
  if balance ≤ maxAmount ∧ reservedPrincipal ≤ maxAmount ∧ bps ≤ bpsDenominator then
    some ⟨balance, reservedPrincipal, balance - reservedPrincipal, bps⟩
  else none

def snapshot (s : Market0Insurance) : Market0Surplus := ⟨s.balance, s.reservedPrincipal⟩
def surplus (s : Market0Insurance) := s.snapshot.surplus
def floor (s : Market0Insurance) := s.reservedPrincipal + s.retainedSurplusFloor

def expectedFloor (s : Market0Insurance) : Option Nat :=
  if s.floor ≤ maxAmount then some s.floor else none

def withdrawableSurplus (s : Market0Insurance) : Option Nat := do
  guard (s.balance ≤ maxAmount)
  return s.balance - (← s.expectedFloor)

/-- Refill an impaired floor before splitting positive growth. Split each
    event separately so that every rounding remainder stays in insurance. -/
def recordProfit (s : Market0Insurance) (amount : Nat) : Option Market0Insurance := do
  guard (0 < amount ∧ s.balance + amount ≤ maxAmount ∧ s.bps ≤ bpsDenominator)
  let deficit := (← s.expectedFloor) - s.balance
  let growth := amount - deficit
  let burn ← mulDivFloor growth s.bps bpsDenominator
  let retained := s.retainedSurplusFloor + (growth - burn)
  guard (burn ≤ growth ∧ retained ≤ maxAmount)
  return { s with balance := s.balance + amount, retainedSurplusFloor := retained }

def setSurplusBuyBurnBps (s : Market0Insurance) (bps : Nat) : Option Market0Insurance :=
  if bps ≤ bpsDenominator then some { s with bps } else none

def recordLoss (s : Market0Insurance) (amount : Nat) : Option Market0Insurance :=
  if 0 < amount ∧ amount ≤ s.balance ∧ s.balance ≤ maxAmount then
    some { s with balance := s.balance - amount }
  else none

def pullSurplus (s : Market0Insurance) (amount : Nat) : Option Market0Insurance :=
  if s.balance ≤ maxAmount ∧ s.floor ≤ maxAmount ∧ amount ≤ s.balance - s.floor then
    some { s with balance := s.balance - amount }
  else none

theorem handoff_protected {s : Market0Insurance} {balance principal bps : Nat}
    (ok : new balance principal bps = some s) : s.withdrawableSurplus = some 0 := by
  unfold new at ok
  split at ok
  · rename_i valid
    cases ok
    have hf : principal + (balance - principal) ≤ maxAmount := by omega
    have hz : balance - (principal + (balance - principal)) = 0 := by omega
    simp [withdrawableSurplus, guard, valid.1, expectedFloor, floor, hf, hz]
  · contradiction

theorem profit_floor_monotone {s t : Market0Insurance} {amount : Nat}
    (ok : s.recordProfit amount = some t) :
    t.balance = s.balance + amount ∧ t.reservedPrincipal = s.reservedPrincipal ∧
    s.floor ≤ t.floor := by
  unfold recordProfit at ok
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := ok
  cases h
  refine ⟨rfl, rfl, Nat.add_le_add_left (Nat.le_add_right _ _) _⟩

theorem pull_protected {s t : Market0Insurance} {amount : Nat}
    (ok : s.pullSurplus amount = some t) :
    t.balance + amount = s.balance ∧ t.floor = s.floor ∧ (0 < amount → s.floor ≤ t.balance) := by
  unfold pullSurplus at ok
  split at ok
  · rename_i valid
    cases ok
    refine ⟨Nat.sub_add_cancel (Nat.le_trans valid.2.2 (Nat.sub_le _ _)), rfl, ?_⟩
    change 0 < amount → s.floor ≤ s.balance - amount
    omega
  · contradiction

end Market0Insurance

structure Schedule where
  startSlot : Nat
  endSlot : Nat
  totalBudget : Nat
  width : Nat
  count : Nat
  bps : Nat
  deriving Repr, BEq

namespace Schedule

def newInterval (startSlot width count : Nat) (s : Market0Insurance)
    (bps := buyBurnBps) : Option Schedule := do
  guard (bps ≤ bpsDenominator ∧ s.bps = bps ∧ 0 < width ∧ 0 < count ∧
    count ≤ intervalCount ∧ startSlot + width * count ≤ maxSlot)
  return ⟨startSlot, startSlot + width * count, ← s.withdrawableSurplus, width, count, bps⟩

def new (startSlot endSlot : Nat) (s : Market0Insurance) (bps := buyBurnBps) : Option Schedule :=
  newInterval startSlot 1 (endSlot - startSlot) s bps

def market0Default (startSlot : Nat) (s : Market0Insurance) (bps := buyBurnBps) : Option Schedule :=
  newInterval startSlot intervalSlots intervalCount s bps

def budgetReleasedBy (s : Schedule) (slot : Nat) : Option Nat := do
  guard (slot ≤ maxSlot)
  if slot ≤ s.startSlot then return 0
  if slot ≥ s.endSlot then return s.totalBudget
  let elapsed := min ((slot - s.startSlot) / s.width) s.count
  mulDivFloor s.totalBudget elapsed s.count

/-- Skip intervals that round to an already released target. Checked products
    in this loop intentionally differ from a single unbounded ceil division. -/
def nextIntervalTargetAfter (s : Schedule) (pulled : Nat) : Option Nat := do
  guard (pulled ≤ maxAmount ∧ s.count ≤ intervalCount)
  if pulled ≥ s.totalBudget then return s.totalBudget
  let first := (← mulDivFloor pulled s.count s.totalBudget) + 1
  for i in List.range' first (s.count + 1 - first) do
    let target ← mulDivFloor s.totalBudget i s.count
    if target > pulled then return target
  return s.totalBudget

end Schedule

structure State where
  schedule : Schedule
  pulled : Nat := 0
  burned : Nat := 0
  deriving Repr, BEq

def State.new (schedule : Schedule) : State := { schedule }

def State.nextReleasableBudgetBy (s : State) (slot : Nat) : Option Nat := do
  guard (s.pulled ≤ maxAmount)
  let released ← s.schedule.budgetReleasedBy slot
  if released ≤ s.pulled then return 0
  let capped := min released (← s.schedule.nextIntervalTargetAfter s.pulled)
  guard (s.pulled ≤ capped)
  return capped - s.pulled

structure Bid where
  bidder : Nat
  coin : Nat
  usdc : Nat
  filled : Nat := 0
  burned : Nat := 0
  deriving Repr, BEq

namespace Bid

def new (bidder coin usdc : Nat) : Option Bid :=
  if 0 < bidder ∧ bidder < 2^256 ∧ 0 < coin ∧ 0 < usdc ∧ coin * usdc ≤ maxAmount
  then some { bidder, coin, usdc } else none

def remainingCoin (b : Bid) : Option Nat :=
  if b.burned ≤ b.coin ∧ b.coin ≤ maxAmount then some (b.coin - b.burned) else none

def remainingUsdc (b : Bid) : Option Nat := do
  guard (b.filled ≤ b.usdc ∧ b.usdc ≤ maxAmount)
  return if (← b.remainingCoin) = 0 then 0 else b.usdc - b.filled

/-- Some 0 means skip this fill. None means arithmetic failure or overfill. -/
def coinForFill (b : Bid) (usdc : Nat) : Option Nat := do
  if usdc = 0 then return 0
  let usdLeft ← b.remainingUsdc
  let coinLeft ← b.remainingCoin
  guard (usdc ≤ usdLeft)
  if usdc = usdLeft then return coinLeft
  mulDivFloor coinLeft usdc usdLeft

def rankable (b : Bid) : Bool :=
  0 < b.bidder && b.bidder < 2^256 && b.burned < b.coin && b.filled < b.usdc &&
  b.coin ≤ maxAmount && b.usdc ≤ maxAmount &&
  (b.coin - b.burned) * (b.usdc - b.filled) ≤ maxAmount

def applyReversal (order : Ordering) (reversed : Bool) : Ordering :=
  if reversed then order.swap else order

/-- Equal integer parts leave two remainders. Inverting them reverses the
    comparison and strictly decreases the left denominator. -/
private def fractionStep (a b c d : Nat) (reversed : Bool) : Ordering :=
  if _hb : b = 0 then .eq
  else if a / b != c / d then applyReversal (compare (a / b) (c / d)) reversed
  else if a % b == 0 then
    if c % d == 0 then .eq else applyReversal .lt reversed
  else if c % d == 0 then applyReversal .gt reversed
  else fractionStep b (a % b) d (c % d) (!reversed)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _hb)

def compareFraction (a b c d : Nat) : Option Ordering := do
  guard (a ≤ maxAmount ∧ 0 < b ∧ b ≤ maxAmount ∧ c ≤ maxAmount ∧ 0 < d ∧ d ≤ maxAmount)
  return fractionStep a b c d false

def compareBidQuality (left right : Nat × Nat) : Option Ordering :=
  compareFraction left.1 left.2 right.1 right.2

private def before (x y : Bid × Nat) : Bool :=
  let a := x.1
  let b := y.1
  match compareBidQuality (a.coin-a.burned, a.usdc-a.filled) (b.coin-b.burned, b.usdc-b.filled) with
  | some .gt => true
  | some .eq => x.2 ≤ y.2
  | _ => false

def topBidIndices (bids : List Bid) : Option (List Nat) :=
  if bids.length ≤ maxBids then
    some (((bids.zipIdx.filter fun x => x.1.rankable).mergeSort before).map Prod.snd)
  else none

end Bid

structure Fill where
  bidder : Nat
  usdc : Nat
  coin : Nat
  deriving Repr, BEq

structure Plan where
  pull : Nat := 0
  burned : Nat := 0
  fills : List Fill := []
  bids : List Bid
  deriving Repr, BEq

structure Execution where
  next : State
  insurance : Market0Insurance
  plan : Plan
  deriving Repr, BEq

namespace State

/-- Plan only the winning fills. A zero or impaired budget skips bid scanning
    entirely. Unrankable bids are ignored and keep their original balances. -/
def planExecution (s : State) (pool : Market0Insurance) (bids : List Bid) (slot : Nat) :
    Option Plan := do
  let cap := min (← s.nextReleasableBudgetBy slot) (← pool.withdrawableSurplus)
  if cap = 0 then return { bids }
  let mut remaining := cap
  let mut plan : Plan := { bids }
  for i in ← Bid.topBidIndices bids do
    if remaining = 0 then break
    let b ← bids[i]?
    let usdc := min remaining (← b.remainingUsdc)
    let coin ← b.coinForFill usdc
    if coin = 0 then continue
    let next := { b with filled := b.filled + usdc, burned := b.burned + coin }
    guard (next.filled ≤ maxAmount ∧ next.burned ≤ maxAmount ∧ plan.burned + coin ≤ maxAmount)
    remaining := remaining - usdc
    plan := { plan with
      burned := plan.burned + coin, bids := plan.bids.set i next,
      fills := ⟨b.bidder, usdc, coin⟩ :: plan.fills }
  return { plan with pull := cap - remaining, fills := plan.fills.reverse }

def executableBudget (s : State) (pool : Market0Insurance) (bids : List Bid) (slot : Nat) :=
  (s.planExecution pool bids slot).map Plan.pull

/-- The input is the caller-provided slice from TwapBuyBurnState.execute.
    Return the entire update together, or refuse it without changing state. -/
def execute (s : State) (pool : Market0Insurance) (bids : List Bid) (slot : Nat) :
    Option Execution := do
  let plan ← s.planExecution pool bids slot
  if plan.pull = 0 then return ⟨s, pool, plan⟩
  let pulled := s.pulled + plan.pull
  let burned := s.burned + plan.burned
  guard (pulled ≤ maxAmount ∧ burned ≤ maxAmount)
  let insurance ← pool.pullSurplus plan.pull
  return ⟨{ s with pulled, burned }, insurance, plan⟩

theorem execution_protected {s : State} {pool : Market0Insurance} {bids : List Bid}
    {slot : Nat} {out : Execution} (ok : s.execute pool bids slot = some out) :
    out.insurance.balance + out.plan.pull = pool.balance ∧
    out.insurance.floor = pool.floor ∧ (0 < out.plan.pull → pool.floor ≤ out.insurance.balance) := by
  unfold execute at ok
  obtain ⟨plan, _, h⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at h
  split at h
  · rename_i non
    cases h
    simp [non]
  · obtain ⟨_, _, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, pull, paid⟩ := Option.bind_eq_some_iff.mp h'
    cases paid
    exact Market0Insurance.pull_protected pull

end State
end DecisionGov.Twap
