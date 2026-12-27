import Init

/-!
Reward epochs from aeyakovenko/percolator-meta@d1a147cc36d3302fc2115d77a8adae7b4fa87241,
residual-distributor/src/lib.rs. This is a pure model over authenticated inputs.
Callers verify the clock, signatures, PDA/account identities and ownership, SPL
vault and mint controls, allowed market/pool tuples, portfolio incarnations and
archive continuity. Keys stand for decoded pubkeys. A list index identifies a
registered stake. Legacy configs, binary decoding and CPIs are outside this model.
-/
set_option autoImplicit false
namespace DecisionGov.Rewards

def max64 : Nat := 2^64 - 1
def max128 : Nat := 2^128 - 1

inductive Cohort where
  | insurance | backing | lp | trader | funding
  deriving BEq, DecidableEq, Repr

def capital (c : Cohort) : Bool := c == .insurance || c == .backing

def family : Cohort → Cohort
  | .trader => .lp
  | c => c

structure Rules where
  start : Nat
  stop : Nat
  window : Nat
  expected : Nat  -- zero selects the vault balance at freeze
  insuranceBps : Nat
  backingBps : Nat
  lpBps : Nat
  fundingBps : Nat
  feeBps : Nat
  deriving Repr, BEq

def traderBps (r : Rules) : Nat :=
  10000 - r.insuranceBps - r.backingBps - r.lpBps - r.fundingBps

def cohortSupply (r : Rules) (supply : Nat) (c : Cohort) : Nat :=
  let bps := match c with
    | .insurance => r.insuranceBps
    | .backing => r.backingBps
    | .lp => r.lpBps
    | .trader => traderBps r
    | .funding => r.fundingBps
  supply * bps / 10000

/-- Nat computes the full u64 by u128 product, including the Rust long-division case. -/
def pointsToAmount (supply points total : Nat) : Nat :=
  if total == 0 || points > total then 0 else supply * points / total

def replaceCohortPoints (total old fresh : Nat) : Option Nat := do
  guard (old ≤ total ∧ total ≤ max128 ∧ total - old + fresh ≤ max128)
  return total - old + fresh

def capResidualPoints (points frozenNet capNet : Nat) : Option Nat := do
  guard (points ≤ max128 ∧ frozenNet ≤ max128 ∧ capNet ≤ max128)
  if frozenNet == 0 || capNet ≥ frozenNet then return points
  guard (points % frozenNet = 0)
  let capped := points / frozenNet * capNet
  guard (capped ≤ max128)
  return capped

def traderLiveCap (priorNet spentAtSnapshot currentNet currentSpent : Nat) : Nat :=
  min (priorNet - (currentSpent - spentAtSnapshot)) currentNet

def fundingPayerCounter (longPaid shortPaid : Nat) : Nat := min max128 (longPaid + shortPaid)
def capitalPoints (principal : Nat) (withdrawn : Bool) := if withdrawn then 0 else principal
def floorLog2 (n : Nat) := n.log2

structure Portfolio where
  received : Nat
  loss : Nat
  spent : Nat
  longPaid : Nat
  shortPaid : Nat
  deriving Repr

def residualCounter (c : Cohort) (p : Portfolio) : Nat :=
  if c == .lp then p.received else p.loss - p.spent

def counter (c : Cohort) (p : Portfolio) : Option Nat := do
  guard (!capital c && [p.received, p.loss, p.spent, p.longPaid, p.shortPaid].all (· ≤ max128))
  return if c == .funding then fundingPayerCounter p.longPaid p.shortPaid else residualCounter c p

inductive Witness where
  | position (principal since : Nat) (withdrawn : Bool)
  -- The terminal amount is the capital returned, with a decoded optional return slot.
  | terminal (principal since : Nat) (returned : Option Nat)
  | flows (p : Portfolio)
  | closedLP  -- authenticated closure, retirement or changed incarnation
  | noPortfolio  -- funding claim only
  deriving Repr

structure Stake where
  cohort : Cohort
  owner : Nat
  recipient : Nat
  ledger : Nat
  start : Nat
  baseline : Nat
  points : Nat := 0
  earnings : Nat := 0
  eligible : Nat := 0  -- crystallization slot for capital, spent snapshot for traders
  claimed : Bool := false
  deriving Repr, BEq

structure State where
  rules : Rules
  stakes : List Stake := []
  frozenAt : Nat := 0
  supply : Nat := 0
  vault : Nat := 0
  deriving Repr, BEq

/-- Denominators are derived from the same stakes that contribute points. Once
    frozen, only claimed flags and vault balances can change. -/
def cohortPoints (s : State) (c : Cohort) : Nat :=
  (s.stakes.map fun t => if t.cohort == c then t.points else 0).sum

def initRewardEpoch (r : Rules) (now marketCount : Nat) : Option State := do
  guard (0 < marketCount ∧ marketCount ≤ 6 ∧ now ≤ r.start ∧ r.start < r.stop ∧
    0 < r.window ∧ r.stop + r.window ≤ max64 ∧ r.expected ≤ max64 ∧ r.feeBps ≤ 10000 ∧
    r.insuranceBps + r.backingBps + r.lpBps + r.fundingBps ≤ 10000)
  return { rules := r }

/-- The owner signs registration. For capital, the position has already been
    authenticated. For portfolio cohorts, include archived totals in the baseline. -/
def registerStart (s : State) (now owner recipient ledger : Nat) (c : Cohort)
    (p : Option Portfolio) : Option State := do
  guard (s.frozenAt = 0 ∧ s.rules.start ≤ now ∧ now < s.rules.stop ∧ recipient ≠ 0)
  guard (!s.stakes.any fun t => t.owner == owner && t.ledger == ledger && family t.cohort == family c)
  let baseline ← match p with
    | some totals => counter c totals
    | none => if capital c then some 0 else none
  let stake : Stake := { cohort := c, owner, recipient, ledger, start := now, baseline }
  return { s with stakes := s.stakes ++ [stake] }

private def capitalValue (w : Witness) (cutoff : Nat) (post : Bool) :
    Option (Nat × Nat × Nat) := do
  match w with
  | .position principal since withdrawn =>
    guard (principal ≤ max64 ∧ since ≤ max64)
    return (capitalPoints principal withdrawn, since, cutoff)
  | .terminal principal since returned =>
    guard (0 < principal ∧ principal ≤ max64 ∧ since ≤ max64)
    match returned with
    | some slot =>
      guard (slot + 1 < 2^40)
      return (principal, since, min slot cutoff)
    | none =>
      guard (!post)
      return (0, since, cutoff)
  | _ => none

private def flowCap (t : Stake) (net spent : Nat) : Nat :=
  if t.cohort == .trader then traderLiveCap t.earnings t.eligible net spent else net

def crystallize (s : State) (index now signer : Nat) (w : Witness) : Option State := do
  let t ← s.stakes[index]?
  guard (s.frozenAt = 0 ∧ s.rules.start ≤ now ∧ now ≤ max64)
  let post := decide (s.rules.stop < now)
  let fresh ← if capital t.cohort then do
      guard (signer = t.owner ∧ now < s.rules.stop + s.rules.window)
      let (principal, since, slot) ← capitalValue w (min now s.rules.stop) post
      let points := min max128 (floorLog2 (slot - max since t.start) * principal)
      pure { t with points, earnings := principal, eligible := slot }
    else do
      let .flows p := w | none
      let net := (← counter t.cohort p) - t.baseline
      if post then
        guard (t.cohort == .trader)
        let capped := flowCap t net p.spent
        let points ← capResidualPoints t.points t.earnings capped
        pure { t with points, earnings := capped, eligible := p.spent }
      else
        let points := if t.cohort == .funding then net else floorLog2 (now - t.start) * net
        pure { t with points, earnings := net, eligible := if t.cohort == .trader then p.spent else 0 }
  let _ ← replaceCohortPoints (cohortPoints s t.cohort) t.points fresh.points
  return { s with stakes := s.stakes.set index fresh }

def freeze (s : State) (now mintSupply vault : Nat) : Option State := do
  guard (s.frozenAt = 0 ∧ s.rules.stop + s.rules.window ≤ now ∧ now ≤ max64 ∧
    mintSupply ≤ max64 ∧ vault ≤ max64 ∧ vault > 0)
  let expected := s.rules.expected
  if expected != 0 then guard (mintSupply = expected ∧ vault ≥ expected)
  return { s with frozenAt := now, supply := if expected == 0 then vault else expected, vault }

def claimPoints (t : Stake) (w : Witness) : Option Nat := do
  if capital t.cohort then
    guard (t.eligible ≤ max64)
    let (principal, since, _) ← capitalValue w t.eligible false
    -- Older terminal snapshots can preserve an already earned cap at claim.
    let live := match w with | .terminal amount _ _ => amount | _ => principal
    let multiplier := floorLog2 (t.eligible - max t.start since)
    return min t.points (min max128 (multiplier * min t.earnings live))
  match t.cohort, w with
  | .funding, .noPortfolio | .lp, .closedLP => return t.points
  | .lp, .flows p | .trader, .flows p =>
    let net := (← counter t.cohort p) - t.baseline
    capResidualPoints t.points t.earnings (flowCap t net p.spent)
  | _, _ => none

structure Payment where
  gross : Nat
  fee : Nat
  paid : Nat
  deriving BEq, Repr

/-- Portfolio fees round UP, including on dust. Capital pays no fee. -/
def payment (r : Rules) (c : Cohort) (gross : Nat) : Payment :=
  let fee := if capital c then 0 else (gross * r.feeBps + 9999) / 10000
  ⟨gross, fee, gross - fee⟩

/-- The destination is an initialized account of the correct mint. The flag
    records a delegate or a nonzero delegated amount. A zero payout still
    consumes this stake's claim. None models an atomic refusal. -/
def claim (s : State) (index signer destinationOwner : Nat) (delegated : Bool)
    (w : Witness) : Option (State × Payment) := do
  let t ← s.stakes[index]?
  guard (s.frozenAt ≠ 0 ∧ !t.claimed ∧ destinationOwner = t.recipient)
  if capital t.cohort then guard (signer = t.owner) else guard (!delegated)
  let denom := cohortPoints s t.cohort
  guard (t.points ≤ denom ∧ denom ≤ max128)
  let pts ← claimPoints t w
  let gross := pointsToAmount (cohortSupply s.rules s.supply t.cohort) pts denom
  let pay := payment s.rules t.cohort gross
  guard (pay.paid ≤ s.vault)
  return ({ s with stakes := s.stakes.set index { t with claimed := true },
                   vault := s.vault - pay.paid }, pay)

private theorem rounded_le (supply total : Nat) (parts : List Nat) :
    (parts.map (fun p => pointsToAmount supply p total)).sum * total ≤ supply * parts.sum := by
  induction parts with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    unfold pointsToAmount
    split
    · simp
    · exact Nat.div_mul_le_self _ _

/-- For any list of capped points whose sum fits the frozen cohort denominator,
    the sum of gross awards cannot exceed that cohort's allocation. -/
theorem no_overallocation (supply total : Nat) (parts : List Nat) (h : parts.sum ≤ total) :
    (parts.map (fun p => pointsToAmount supply p total)).sum ≤ supply := by
  cases total with
  | zero =>
    clear h
    induction parts with
    | nil => simp
    | cons p ps ih =>
      simpa only [List.map_cons, List.sum_cons, show pointsToAmount supply p 0 = 0 by
        simp [pointsToAmount], Nat.zero_add] using ih
  | succ n =>
    exact Nat.le_of_mul_le_mul_right
      (Nat.le_trans (rounded_le supply (n+1) parts) (Nat.mul_le_mul_left supply h)) (Nat.succ_pos n)

theorem payment_conserved (r : Rules) (c : Cohort) (gross : Nat) (h : r.feeBps ≤ 10000) :
    (payment r c gross).paid + (payment r c gross).fee = gross := by
  apply Nat.sub_add_cancel
  split
  · exact Nat.zero_le _
  · have bound := Nat.mul_le_mul_left gross h
    omega

end DecisionGov.Rewards
