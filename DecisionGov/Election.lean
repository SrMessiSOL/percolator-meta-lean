import DecisionGov.Distribution

/-!
Executable specification of one Genesis election for one fixed COIN vault.
Source: aeyakovenko/percolator-meta @ d1a147cc, genesis-vote/src/lib.rs.
The inputs model an authenticated clock, owners and their nominal principal.
A successful pool operation is a precondition for changing principal here.
This model never pays insurance, prices shares or counts COIN as voting power.
-/

set_option autoImplicit false
namespace DecisionGov.Election

structure Proposal where
  id : Nat
  creator : Nat
  entries : Distribution.Plan
  deriving Repr

structure Position where
  owner : Nat
  principal : Nat := 0
  nonce : Nat := 0
  choice : Option Nat := none
  weight : Nat := 0
  deriving Repr

structure State where
  started : Nat
  depositEnd : Nat
  votingEnd : Nat
  triggerEnd : Nat
  claimWindow : Nat
  supply : Nat
  clock : Nat
  proposals : List Proposal := []
  positions : List Position := []
  winner : Option Nat := none
  award : Option Distribution.State := none
  refundsStarted : Bool := false
  deriving Repr

private def key (n : Nat) := decide (0 < n ∧ n < 2^256)
private def timeOK (st : State) (now : Nat) := decide (st.clock ≤ now ∧ now < 2^64)

def start (s w d claimWindow supply : Nat) : Option State :=
  if 0 < w ∧ w ≤ d ∧ s + d + w < 2^64 ∧
     0 < claimWindow ∧ claimWindow < 2^64 ∧ 0 < supply ∧ supply < 2^64 then
    some { started := s, depositEnd := s+w, votingEnd := s+d, triggerEnd := s+d+w,
           claimWindow, supply, clock := s }
  else none

def outstanding (st : State) := (st.positions.map Position.principal).sum

private def recorded (p : Position) : Nat :=
  if p.choice.isSome then min p.weight p.principal else 0

def voted (st : State) := (st.positions.map recorded).sum

private def weightFor (id : Nat) (p : Position) : Nat :=
  if p.choice == some id then recorded p else 0

def support (st : State) (id : Nat) := (st.positions.map (weightFor id)).sum

private def lookup (st : State) (owner : Nat) : Option Position :=
  st.positions.find? (fun p => p.owner == owner)

private def proposal (st : State) (id : Nat) : Option Proposal :=
  st.proposals.find? (fun p => p.id == id)

private def write (st : State) (now : Nat) (p : Position) : State :=
  { st with clock := now, positions := p :: st.positions.filter (fun x => x.owner != p.owner) }

/-- Each proposal contains its final, complete plan. There is no append operation. -/
def register (st : State) (now signer creator id : Nat)
    (entries : Distribution.Plan) : Option State :=
  if timeOK st now && now < st.votingEnd && key signer && signer == creator &&
     key id && (proposal st id).isNone && Distribution.valid st.supply entries then
    some { st with clock := now, proposals := ⟨id, creator, entries⟩ :: st.proposals }
  else none

/-- Top-ups change the live denominator immediately. The old ballot keeps its weight. -/
def deposit (st : State) (now owner amount : Nat) : Option State :=
  if timeOK st now && key owner && now < st.depositEnd && 0 < amount &&
      outstanding st + amount < 2^64 then
    let p := (lookup st owner).getD { owner }
    some (write st now { p with principal := p.principal + amount })
  else none

/-- One active proposal per owner. A refresh replaces the previous weight. -/
def back (st : State) (now owner id nonce expectedPrincipal : Nat) : Option State := do
  let p ← lookup st owner
  guard (timeOK st now && now < st.votingEnd && (proposal st id).isSome &&
    p.nonce == nonce && 0 < p.principal && p.principal == expectedPrincipal &&
    (p.choice.isNone || p.choice == some id))
  let next := if p.choice.isSome then nonce + 1 else nonce
  guard (next < 2^64)
  return write st now { p with nonce := next, choice := some id, weight := p.principal }

private def unlock (p : Position) : Position :=
  { p with nonce := p.nonce + 1, choice := none, weight := 0 }

/-- Retraction remains possible after the vote closes and after the award is sealed. -/
def retract (st : State) (now owner id nonce : Nat) : Option State := do
  let p ← lookup st owner
  guard (timeOK st now && p.choice == some id && nonce == p.nonce && nonce + 1 < 2^64)
  return write st now (unlock p)

/-- Mirror an ordinary principal retirement already authorized by the pool. -/
def withdraw (st : State) (now owner amount : Nat) : Option State := do
  let p ← lookup st owner
  guard (timeOK st now && p.choice.isNone && 0 < amount && amount ≤ p.principal)
  return write st now { p with principal := p.principal - amount }

/-- Mirror terminal retirement of an entire position. No quote payout is implied.
    The pool must verify the resolved, empty market and authorize settlement. -/
def retire (st : State) (now owner : Nat) (resolvedEmpty : Bool) : Option State := do
  let p ← lookup st owner
  guard (timeOK st now && resolvedEmpty && 0 < p.principal && st.votingEnd ≤ now &&
    (st.winner.isSome || st.triggerEnd ≤ now))
  let q := if p.choice.isSome then unlock p else p
  guard (q.nonce < 2^64)
  let next := write st now { q with principal := 0 }
  return { next with refundsStarted := st.refundsStarted || st.winner.isNone }

def eligible (st : State) (now id : Nat) : Prop :=
  st.clock ≤ now ∧ st.votingEnd ≤ now ∧ now < st.triggerEnd ∧
  st.winner = none ∧ st.award = none ∧ st.refundsStarted = false ∧
  outstanding st < 2 * voted st ∧ voted st < 2 * support st id

instance (st : State) (now id : Nat) : Decidable (eligible st now id) := by
  unfold eligible
  infer_instance

/-- Anyone can trigger in the finite post-vote interval. Recheck current
    principal and seal exactly the registered plan in one transition. -/
def trigger (st : State) (now id : Nat) : Option State :=
  if eligible st now id then
    match proposal st id with
    | none => none
    | some p =>
      match Distribution.seal st.supply p.entries now
          (Distribution.windowEnd now st.claimWindow) with
      | none => none
      | some a => some { st with clock := now, winner := some id, award := some a }
  else none

private theorem sum_bound (f g : Position → Nat) (h : ∀ p, f p ≤ g p)
    (ps : List Position) : (ps.map f).sum ≤ (ps.map g).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih => simpa using Nat.add_le_add (h p) ih

theorem tally_bound (st : State) (id : Nat) :
    support st id ≤ voted st ∧ voted st ≤ outstanding st := by
  constructor
  · apply sum_bound
    intro p
    unfold weightFor
    split <;> simp
  · apply sum_bound
    intro p
    unfold recorded
    split
    · exact Nat.min_le_right _ _
    · exact Nat.zero_le _

theorem trigger_requires {st next : State} {now id : Nat}
    (h : trigger st now id = some next) : eligible st now id := by
  unfold trigger at h
  split at h
  · assumption
  · contradiction

theorem trigger_conserves {st next : State} {now id : Nat}
    (h : trigger st now id = some next) :
    next.winner = some id ∧ ∃ a, next.award = some a ∧ Distribution.conserved a ∧
      a.supply = st.supply ∧ Distribution.total a.plan = st.supply ∧ a.closed = false := by
  unfold trigger at h
  split at h
  · split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i a ha
        cases h
        have hc := Distribution.seal_conserved ha
        refine ⟨rfl, a, rfl, hc, ?_⟩
        unfold Distribution.seal at ha
        split at ha
        · cases ha
          simpa [Distribution.conserved] using hc
        · contradiction
  · contradiction

theorem no_reseal {st next : State} {now id : Nat}
    (h : trigger st now id = some next) (later other : Nat) :
    trigger next later other = none := by
  have hw := (trigger_conserves h).1
  have no : ¬ eligible next later other := fun ok => by
    have empty := ok.2.2.2.1
    rw [hw] at empty
    contradiction
  simp [trigger, no]

private theorem disjoint (i j : Nat) (different : i ≠ j) (ps : List Position) :
    (ps.map (weightFor i)).sum + (ps.map (weightFor j)).sum ≤ (ps.map recorded).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have bound : weightFor i p + weightFor j p ≤ recorded p := by
      by_cases hi : p.choice = some i
      · simp [weightFor, hi, different]
      · simp [weightFor, hi]
        split <;> simp
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Even before the first seal, two different plans cannot both have
    a strict majority of votes in the same live snapshot. -/
theorem unique_majority {st : State} {t u i j : Nat}
    (a : eligible st t i) (b : eligible st u j) : i = j := by
  have ai := a.2.2.2.2.2.2.2
  have bj := b.2.2.2.2.2.2.2
  by_cases h : i = j
  · exact h
  · have bound : support st i + support st j ≤ voted st := disjoint i j h st.positions
    omega

/-- In every closed history from a winning election, every original atom
    was either paid to a recipient or burned. -/
theorem closed_accounting {st next : State} {now id : Nat}
    {first last : Distribution.State} (h : trigger st now id = some next)
    (ha : next.award = some first) (hs : Distribution.History first last)
    (closed : last.closed = true) :
    last.claimed + last.burned = st.supply := by
  obtain ⟨_, a, award, hc, supply, _, initial⟩ := trigger_conserves h
  rw [ha] at award
  cases award
  have empty : last.remaining = [] := by
    cases hs with
    | start => simp [initial] at closed
    | paid _ hp =>
      unfold Distribution.claimTo at hp
      split at hp
      · rename_i ok
        cases hp
        simp_all
      · contradiction
    | expired _ he => exact (Distribution.expired_balance he).1
  have result := Distribution.history_conserved hs hc
  have same : last.supply = first.supply :=
    congrArg Prod.fst (Distribution.history_immutable hs)
  simpa [Distribution.conserved, empty, Distribution.total, same, supply] using result

end DecisionGov.Election
