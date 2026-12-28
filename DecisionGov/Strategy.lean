import DecisionGov.Election
import DecisionGov.Genesis

/-!
An offline extension of the Genesis election. A vote selects an allocation
AND its liquidity terms. There is no second choice of terms at settlement.

The caller authenticates signers, the DAO vault, token mints, custody, a
monotone clock and globally unique transfer references. A quote receipt is
net of obligations, settled exactly once in a dedicated account. Account
balances cannot leave that account except by the modeled first deposit.
There is no transfer, market launch or authority check on a live network.
-/
set_option autoImplicit false

namespace DecisionGov.Strategy
open Bootstrap

inductive IfShort where
  | wait | spotOnly
  deriving BEq, Repr

structure Terms where
  plan : Genesis.Plan
  ifShort : IfShort

inductive Choice where
  | noLP
  | voluntary (provider : Nat) (terms : Terms)
  | daoOwned (terms : Terms)

structure Offer where
  id : Nat
  creator : Nat
  entries : Distribution.Plan
  choice : Choice

structure Campaign where
  private mk ::
  dao : Nat
  election : Election.State
  offers : List Offer

def lookup (c : Campaign) (id : Nat) : Option Offer :=
  c.offers.find? (fun o => o.id == id)

private def key (id : Nat) : Bool := decide (0 < id ∧ id < 2^256)

def start (dao s w d claimWindow supply : Nat) : Option Campaign := do
  guard (key dao)
  return ⟨dao, ← Election.start s w d claimWindow supply, []⟩

/-- Even with unlimited quote, a proposed position must be achievable with
    the provider's own allocation and the offer's lot limit. -/
def feasible (terms : Terms) (allocation : Nat) : Bool :=
  let p := terms.plan
  let minimum := match terms.ifShort with
    | .wait => Genesis.minimumLots p
    | .spotOnly => Genesis.ceilDiv Genesis.firstQuote p.lot.quote
  let need := Genesis.pair p minimum
  Genesis.valid p ⟨allocation, 0, 0, 0, 0, 0, 0⟩ &&
    decide (0 < minimum ∧ minimum ≤ p.maxLots ∧ need.base ≤ allocation ∧
      need.quote < 2^64)

def admissible (dao : Nat) (o : Offer) : Bool :=
  match o.choice with
  | .noLP => true
  | .voluntary who terms =>
    key who && who != dao && feasible terms (Distribution.due who o.entries)
  | .daoOwned terms => feasible terms (Distribution.due dao o.entries)

def register (c : Campaign) (now signer : Nat) (o : Offer) : Option Campaign :=
  if (lookup c o.id).isNone && admissible c.dao o then
    (Election.register c.election now signer o.creator o.id o.entries).map fun vote =>
      ⟨c.dao, vote, o :: c.offers⟩
  else none

def deposit (c : Campaign) (now owner amount : Nat) : Option Campaign :=
  (Election.deposit c.election now owner amount).map fun e => { c with election := e }

def back (c : Campaign) (now owner id nonce expectedPrincipal : Nat) : Option Campaign :=
  (Election.back c.election now owner id nonce expectedPrincipal).map fun e =>
    { c with election := e }

def retract (c : Campaign) (now owner id nonce : Nat) : Option Campaign :=
  (Election.retract c.election now owner id nonce).map fun e => { c with election := e }

def withdraw (c : Campaign) (now owner amount : Nat) : Option Campaign :=
  (Election.withdraw c.election now owner amount).map fun e => { c with election := e }

structure State where
  private mk ::
  dao : Nat
  winner : Offer
  award : Distribution.State
  clock : Nat
  coin : Nat := 0
  voluntary : Nat := 0
  surplus : Nat := 0
  receipts : List Nat := []
  position : Option Pool := none

/-- Start with no funds under management. Only the election's actual winner
    and exact sealed entries can be imported. -/
def trigger (c : Campaign) (now id : Nat) : Option State :=
  match lookup c id, Election.trigger c.election now id with
  | some o, some vote =>
    match vote.award with
    | some award =>
      if vote.winner = some o.id ∧ award.plan = o.entries then
        some { dao := c.dao, winner := o, award, clock := now }
      else none
    | none => none
  | _, _ => none

def provider (s : State) : Option Nat :=
  match s.winner.choice with
  | .noLP => none
  | .voluntary owner _ => some owner
  | .daoOwned _ => some s.dao

def termsOf (s : State) : Option Terms :=
  match s.winner.choice with
  | .noLP => none
  | .voluntary _ terms | .daoOwned terms => some terms

/-- Other recipients still claim their awards. Only the designated provider's
    own completed claim credits the potential LP budget. -/
def claim (s : State) (now signer : Nat) : Option State := do
  guard (s.clock ≤ now)
  let award ← Distribution.claim s.award signer now
  let coin := if provider s == some signer then
    s.coin + Distribution.due signer s.award.remaining else s.coin
  return { s with award, coin, clock := now }

def expire (s : State) (now : Nat) : Option State := do
  guard (s.clock ≤ now)
  let award ← Distribution.expire s.award now
  return { s with award, clock := now }

inductive Source where
  | voluntary | settledSurplus | principal | pledged | encumbered | unrealized
  deriving BEq, Repr, DecidableEq

structure Receipt where
  id : Nat
  owner : Nat
  source : Source
  amount : Nat
  received : Bool
  spendable : Bool

def allowed (s : State) (r : Receipt) : Bool :=
  r.received && r.spendable && provider s == some r.owner &&
    decide (r.source = .voluntary ∨ (r.source = .settledSurplus ∧ r.owner = s.dao))

def quote (s : State) := s.voluntary + s.surplus

/-- Quote amounts in the same raw units as the elected liquidity target. -/
structure SurplusAllocation where
  liquidity : Nat
  pendingFutarchy : Nat

/-- New DAO funding policy. The caller supplies a fresh settlement net of
    market obligations and insurance requirements. The gap excludes quote
    already committed to liquidity. Once Genesis hands control to futarchy
    the gap is zero, regardless of later changes to the LP reserves.
    This calculation does not move tokens or authorize spending. -/
def allocateNetSurplus (remainingQuote netSurplus : Nat) : SurplusAllocation :=
  let liquidity := min remainingQuote netSurplus
  { liquidity, pendingFutarchy := netSurplus - liquidity }

/-- A receipt has one identity across all sources. A private LP cannot take
    protocol surplus. The identity denotes a transfer, not a balance snapshot. -/
def credit (s : State) (now : Nat) (r : Receipt) : Option State :=
  if allowed s r && key r.id && s.position.isNone &&
      decide (s.clock ≤ now ∧ now < 2^64 ∧ 0 < r.amount ∧
        quote s + r.amount < 2^64 ∧ r.id ∉ s.receipts) then
    let next := { s with receipts := r.id :: s.receipts, clock := now }
    if r.source == .voluntary then some { next with voluntary := s.voluntary + r.amount }
    else some { next with surplus := s.surplus + r.amount }
  else none

def budget (s : State) : Genesis.Balances :=
  { claimedCoin := s.coin, voluntaryQuote := s.voluntary, settledQuote := s.surplus }

inductive Phase where
  | noLP | wait | spotOnly | reservesMet | funded
  deriving BEq, Repr

/-- Reserve projection only. An actual stake and observed balances are
    checked separately, after funding. -/
def assess (s : State) : Phase :=
  match termsOf s with
  | none => .noLP
  | some t =>
    let pool := Genesis.proposed t.plan (budget s)
    if s.position.isSome then .funded
    else if pool.base == 0 || pool.quote < Genesis.firstQuote then .wait
    else if ready pool t.plan.requirements t.plan.requirements.minStake then .reservesMet
    else if t.ifShort == .spotOnly then .spotOnly
    else .wait

/-- A vote never signs for the provider. The provider must consent and own
    the resulting position. An explicit spot-only policy may start smaller. -/
def fund (s : State) (signer positionOwner : Nat) : Option State :=
  match termsOf s with
  | none => none
  | some t =>
    if s.position.isNone && provider s == some signer && signer == positionOwner &&
        (assess s == .reservesMet || assess s == .spotOnly) then
      some { s with position := some (Genesis.proposed t.plan (budget s)) }
    else none

def unspent (s : State) : Pool :=
  let used := s.position.getD ⟨0, 0⟩
  ⟨s.coin - used.base, quote s - used.quote⟩

/-- Check a fresh observation tied to the selected position. A deposit is
    already reflected in actual reserves and is never added a second time. -/
structure Observation where
  actual : Pool
  stake : Nat
  owner : Nat
  matchingMarket : Bool
  inSpotMode : Bool
  matchingDraft : Bool

def preflight (s : State) (o : Observation) : Bool :=
  match termsOf s with
  | none => false
  | some t =>
    s.position.isSome && provider s == some o.owner && o.matchingMarket &&
      o.inSpotMode && o.matchingDraft && ready o.actual t.plan.requirements o.stake

/-! ## Election and funding guarantees -/

theorem registration_preserves {c next : Campaign} {now signer id : Nat} {o old : Offer}
    (h : register c now signer o = some next) (prev : lookup c id = some old) :
    lookup next id = some old := by
  unfold register at h
  split at h
  · rename_i ok
    have hn : o.id ≠ id := by
      intro he
      simp [he, prev] at ok
    cases e : Election.register c.election now signer o.creator o.id o.entries with
    | none => simp [e] at h
    | some vote =>
      simp [e] at h
      subst next
      simpa [lookup, hn] using prev
  · contradiction

theorem trigger_is_winner {c : Campaign} {now id : Nat} {s : State}
    (h : trigger c now id = some s) :
    lookup c id = some s.winner ∧ s.winner.id = id ∧ s.award.plan = s.winner.entries ∧
    ∃ vote, Election.trigger c.election now id = some vote ∧ vote.winner = some id ∧
      vote.award = some s.award := by
  unfold trigger at h
  split at h
  · rename_i o v ho hv
    split at h
    · rename_i award ha
      split at h
      · rename_i ok
        cases h
        have find := List.find?_some (l := c.offers) (p := fun e : Offer => e.id == id) ho
        have hid : o.id = id := beq_iff_eq.mp find
        exact ⟨ho, hid, ok.2, v, hv, hid ▸ ok.1, ha⟩
      · contradiction
    · contradiction
  · contradiction

theorem credit_sources {s next : State} {now : Nat} {r : Receipt}
    (h : credit s now r = some next) :
    r.received = true ∧ r.spendable = true ∧ provider s = some r.owner ∧
    (r.source = .voluntary ∨ (r.source = .settledSurplus ∧ r.owner = s.dao)) ∧
    r.id ∉ s.receipts ∧ next.receipts = r.id :: s.receipts ∧
    quote next = quote s + r.amount ∧ quote next < 2^64 := by
  unfold credit at h
  split at h
  · rename_i ok
    simp only [allowed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨received, spendable⟩, dest⟩, source⟩, _⟩, _⟩, _, _, _, bound, fresh⟩ := ok
    refine ⟨received, spendable, dest, source, fresh, ?_⟩
    unfold quote at *
    split at h <;> cases h <;> dsimp only <;> exact ⟨rfl, by omega, by omega⟩
  · contradiction

theorem fund_terms {s next : State} {signer owner : Nat}
    (h : fund s signer owner = some next) :
    provider s = some signer ∧ signer = owner ∧
    ∃ t, termsOf s = some t ∧
      next.position = some (Genesis.proposed t.plan (budget s)) ∧
      next.winner = s.winner ∧ next.coin = s.coin ∧ quote next = quote s := by
  unfold fund at h
  split at h
  · contradiction
  · rename_i t ht
    split at h
    · rename_i ok
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ⟨ok.1.1.2, ok.1.2, t, ht, rfl, rfl, rfl, rfl⟩
    · contradiction

/-- The chosen pair fits both delivered balances. All donated and settled
    quote counts once across the position and the provider's unspent funds. -/
theorem fund_conserves {s next : State} {signer owner : Nat}
    (h : fund s signer owner = some next) :
    ∃ p, next.position = some p ∧
      p.base + (unspent next).base = s.coin ∧
      p.quote + (unspent next).quote = quote s := by
  obtain ⟨_, _, t, _, pos, _, hc, hq⟩ := fund_terms h
  have limits := Genesis.bounded t.plan (budget s)
  dsimp [budget, Genesis.available] at limits
  refine ⟨_, pos, ?_⟩
  simp only [unspent, pos, Option.getD_some, hc, hq]
  unfold quote budget
  constructor <;> omega

theorem preflight_thresholds {s : State} {o : Observation} {t : Terms}
    (ht : termsOf s = some t) (h : preflight s o = true) :
    o.stake ≥ t.plan.requirements.minStake ∧
    o.actual.base ≥ 2 * max 1 t.plan.requirements.minBase ∧
    o.actual.quote ≥ 2 * max 1 t.plan.requirements.minQuote := by
  simp only [preflight, ht, Bool.and_eq_true] at h
  have hr := h.2
  unfold ready allocation at hr
  have bounds := of_decide_eq_true hr
  dsimp only at bounds
  omega

/-- Claims and burns are still possible after funding. Neither of them nor
    any intervening credit can reopen a spent receipt or a funded position. -/
inductive Step : State → State → Prop where
  | paid {s t : State} {now signer : Nat} : claim s now signer = some t → Step s t
  | expired {s t : State} {now : Nat} : expire s now = some t → Step s t
  | credited {s t : State} {now : Nat} {r : Receipt} : credit s now r = some t → Step s t
  | funded {s t : State} {signer owner : Nat} : fund s signer owner = some t → Step s t

inductive History : State → State → Prop where
  | start (s : State) : History s s
  | advance {s t u : State} : History s t → Step t u → History s u

def preserves (s t : State) : Prop :=
  t.dao = s.dao ∧ t.winner = s.winner ∧
  (∀ id, id ∈ s.receipts → id ∈ t.receipts) ∧
  (∀ p, s.position = some p → t.position = some p)

theorem step_preserves {s t : State} (h : Step s t) : preserves s t := by
  cases h with
  | @paid now signer ok =>
    unfold claim at ok
    cases c : Distribution.claim s.award signer now <;>
      by_cases clock : s.clock ≤ now <;> simp [clock, guard, c] at ok
    all_goals cases ok
    simp [preserves]
  | @expired now ok =>
    unfold expire at ok
    cases c : Distribution.expire s.award now <;>
      by_cases clock : s.clock ≤ now <;> simp [clock, guard, c] at ok
    all_goals cases ok
    simp [preserves]
  | credited ok =>
    unfold credit at ok
    split at ok
    · split at ok <;> cases ok <;> simp [preserves] <;> exact fun _ hit => Or.inr hit
    · contradiction
  | funded ok =>
    unfold fund at ok
    split at ok
    · contradiction
    · split at ok
      · rename_i yes
        have empty := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp yes).1).1).1
        cases ok
        simp [preserves, Option.isNone_iff_eq_none.mp empty]
      · contradiction

theorem history_preserves {s t : State} (h : History s t) : preserves s t := by
  induction h with
  | start => simp [preserves]
  | advance _ step ih =>
    obtain ⟨da, wa, ra, pa⟩ := ih
    obtain ⟨db, wb, rb, pb⟩ := step_preserves step
    exact ⟨db.trans da, wb.trans wa, fun id h => rb id (ra id h), fun p h => pb p (pa p h)⟩

theorem no_receipt_replay {s t u : State} {now : Nat} {r another : Receipt}
    (h : credit s now r = some t) (hist : History t u)
    (same : another.id = r.id) (later : Nat) : credit u later another = none := by
  obtain ⟨_, _, _, _, _, recorded, _⟩ := credit_sources h
  have used := (history_preserves hist).2.2.1 another.id (by simp [recorded, same])
  simp [credit, used]

theorem no_second_position {s t u : State} {signer owner : Nat}
    (h : fund s signer owner = some t) (hist : History t u)
    (other recipient : Nat) : fund u other recipient = none := by
  obtain ⟨_, _, _, _, pos, _⟩ := fund_terms h
  have issued := (history_preserves hist).2.2.2 _ pos
  unfold fund
  split <;> simp [issued]

end DecisionGov.Strategy
