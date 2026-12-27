import DecisionGov.Bootstrap

/-!
Offline funding model for a *new* DAO. Amounts are integer token units.
Evidence is a set of assumptions for simulation, never on-chain authority.
-/
set_option autoImplicit false

namespace DecisionGov.Genesis
open Bootstrap

/-- Pinned MetaDAO v0.6.0 first deposit floor, in quote base units. -/
def firstQuote : Nat := 100000

structure Plan where
  lot : Pool
  maxLots : Nat
  requirements : Requirements

/-- The first three fields describe disjoint, spendable balances already
    delivered to the LP provider for this purpose, net of all obligations. -/
structure Balances where
  claimedCoin : Nat
  settledQuote : Nat
  voluntaryQuote : Nat := 0
  insurancePrincipal : Nat := 0
  encumberedQuote : Nat := 0
  unrealizedSurplus : Nat := 0
  pledgedQuote : Nat := 0

structure Evidence where
  genesisSealed : Bool
  allocationClaimed : Bool
  correctMints : Bool
  accountsUsable : Bool
  sameProvider : Bool
  providerIsDaoVault : Bool
  positionAuthorityIsDaoVault : Bool
  genesisAuthorityVerified : Bool
  initialDepositOnly : Bool

def verified (a : Evidence) : Bool :=
  a.genesisSealed && a.allocationClaimed && a.correctMints && a.accountsUsable &&
  a.sameProvider && a.providerIsDaoVault && a.positionAuthorityIsDaoVault &&
  a.genesisAuthorityVerified && a.initialDepositOnly

def available (b : Balances) : Pool :=
  ⟨b.claimedCoin, b.settledQuote + b.voluntaryQuote⟩

def valid (p : Plan) (b : Balances) : Bool :=
  decide (0 < p.lot.base ∧ 0 < p.lot.quote ∧
    p.lot.base < 2^64 ∧ p.lot.quote < 2^64 ∧ p.maxLots < 2^64 ∧
    (available b).base < 2^64 ∧ (available b).quote < 2^64 ∧
    2 * p.requirements.minBase < 2^64 ∧ 2 * p.requirements.minQuote < 2^64 ∧
    p.requirements.minStake < 2^64)

def ceilDiv (x d : Nat) : Nat := (x + d - 1) / d

def minimumLots (p : Plan) : Nat :=
  max (ceilDiv (2 * max 1 p.requirements.minBase) p.lot.base)
    (ceilDiv (max firstQuote (2 * max 1 p.requirements.minQuote)) p.lot.quote)

def lots (p : Plan) (b : Balances) : Nat :=
  min p.maxLots (min ((available b).base / p.lot.base) ((available b).quote / p.lot.quote))

def pair (p : Plan) (n : Nat) : Pool := ⟨n * p.lot.base, n * p.lot.quote⟩

def proposed (p : Plan) (b : Balances) : Pool := pair p (lots p b)

/-- Asset gap at the chosen ratio. A low cap or missing authority cannot
    be fixed by a contribution. Report those separately. Stake is external. -/
def missing (p : Plan) (b : Balances) : Pool :=
  let need := pair p (minimumLots p)
  ⟨need.base - (available b).base, need.quote - (available b).quote⟩

inductive Phase where
  | invalidInput | holdForAuthority | capBelowMinimum
  | insufficientSpot | spotOnly | canFund
  deriving BEq, Repr

/-- Only forecast the reserve check here. Stake and observed pool balances
    must be checked again, independently, before launching a proposal. -/
def assess (p : Plan) (b : Balances) (a : Evidence) : Phase :=
  let target := pair p (minimumLots p)
  if !valid p b || target.base ≥ 2^64 || target.quote ≥ 2^64 then .invalidInput
  else if !verified a then .holdForAuthority
  else if p.maxLots < minimumLots p then .capBelowMinimum
  else
    let q := proposed p b
    if q.base == 0 || q.quote < firstQuote then .insufficientSpot
    else if ready q p.requirements p.requirements.minStake then .canFund
    else .spotOnly

/-- Optional conservative policy, no transfers. The perps engine is separate. -/
def planDeposit (p : Plan) (b : Balances) (a : Evidence) : Option Pool :=
  if assess p b a == .canFund then some (proposed p b) else none

structure Observed where
  actual : Pool
  stake : Nat
  matchesDaoAndMints : Bool
  inSpotMode : Bool
  draftForThisDao : Bool
  confirmedDaoPosition : Bool

def passesPreflight (r : Requirements) (o : Observed) : Bool :=
  o.matchesDaoAndMints && o.inSpotMode && o.draftForThisDao && o.confirmedDaoPosition &&
    ready o.actual r o.stake

theorem ignores_protected (p : Plan) (b : Balances) (a : Evidence) (i c u v : Nat) :
    planDeposit p { b with
      insurancePrincipal := i, encumberedQuote := c
      unrealizedSurplus := u, pledgedQuote := v } a = planDeposit p b a := by
  rfl

theorem bounded (p : Plan) (b : Balances) :
    (proposed p b).base ≤ (available b).base ∧
    (proposed p b).quote ≤ (available b).quote := by
  have hb : lots p b ≤ (available b).base / p.lot.base :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hq : lots p b ≤ (available b).quote / p.lot.quote :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hb) (Nat.div_mul_le_self _ _),
    Nat.le_trans (Nat.mul_le_mul_right _ hq) (Nat.div_mul_le_self _ _)⟩

theorem missing_evidence_blocks (p : Plan) (b : Balances) (a : Evidence)
    (h : verified a = false) : planDeposit p b a = none := by
  unfold planDeposit assess
  simp [h]
  split <;> rfl

/-- A planned first deposit could meet both reserve floors at the moment of
    deposit. No implication is made about later prices or actual stake. -/
theorem planned_reserves {p : Plan} {b : Balances} {a : Evidence} {q : Pool}
    (h : planDeposit p b a = some q) :
    q.base ≤ (available b).base ∧ q.quote ≤ (available b).quote ∧
    firstQuote ≤ q.quote ∧ ready q p.requirements p.requirements.minStake = true := by
  unfold planDeposit at h
  split at h
  · rename_i ok
    have eq := Option.some.inj h
    subst q
    refine ⟨(bounded p b).1, (bounded p b).2, ?_⟩
    unfold assess at ok
    dsimp only at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · contradiction
    rename_i floorOk
    split at ok
    · rename_i forecast
      exact ⟨Nat.le_of_not_lt (fun low => floorOk (by simp [low])), forecast⟩
    · contradiction
  · contradiction

theorem observed_ready {r : Requirements} {o : Observed}
    (ok : passesPreflight r o = true) : ready o.actual r o.stake = true := by
  exact (Bool.and_eq_true_iff.mp ok).2

end DecisionGov.Genesis
