import Init

/-!
Genesis distribution of an already funded COIN vault, in integer base units.
Reference: aeyakovenko/percolator-meta at d1a147cc36d3302fc2115d77a8adae7b4fa87241,
distribution/src/lib.rs (seal_winner, claim, burn) and the Genesis vote rule.

The caller authenticates the winner, the revoked mint and freeze authorities,
the vault holding the whole supply, the clock, the signer and an initialized
destination of the right mint. Identities here stand for decoded 32-byte keys.
The Genesis policy requires 100% allocation. This model further requires one
entry per recipient, consolidating amounts before voting. The Rust distributor
by itself permits multiple indexed entries for the same key.
-/

set_option autoImplicit false

namespace DecisionGov.Distribution

abbrev Recipient := Nat

structure Entry where
  recipient : Recipient
  amount : Nat
  deriving Repr, BEq, DecidableEq

abbrev Plan := List Entry

def total (entries : Plan) : Nat := (entries.map Entry.amount).sum

private def strictKeys : List Recipient → Bool
  | a :: b :: rest => decide (a < b) && strictKeys (b :: rest)
  | _ => true

/-- Match the 10,000-entry cap. Sum using unbounded arithmetic so wrapped
    input cannot be mistaken for the exact supply. Sorting preserves plan order
    because only a temporary list of keys is sorted. -/
def valid (supply : Nat) (entries : Plan) : Bool :=
  decide (0 < supply ∧ supply < 2^64 ∧ 0 < entries.length ∧ entries.length ≤ 10000) &&
  entries.all (fun e => decide (0 < e.recipient ∧ e.recipient < 2^256 ∧
    0 < e.amount ∧ e.amount < 2^64)) &&
  strictKeys ((entries.map Entry.recipient).mergeSort) &&
  total entries == supply

structure State where
  supply : Nat
  sealedAt : Nat
  deadline : Nat
  plan : Plan
  remaining : Plan
  claimed : Nat
  burned : Nat
  closed : Bool
  deriving Repr, BEq, DecidableEq

def conserved (s : State) : Prop :=
  total s.remaining + s.claimed + s.burned = s.supply

/-- The upstream claim window uses saturating slot arithmetic. -/
def windowEnd (now window : Nat) : Nat := min (now + window) (2^64 - 1)

/-- Called once by the decider for the winning allocation. The deadline
    is the first slot at which anyone may burn the unclaimed balance. -/
def «seal» (supply : Nat) (entries : Plan) (now deadline : Nat) : Option State :=
  if valid supply entries && decide (now < deadline ∧ deadline < 2^64) then
    some ⟨supply, now, deadline, entries, entries, 0, 0, false⟩
  else none

def due (signer : Recipient) (entries : Plan) : Nat :=
  total (entries.filter fun e => e.recipient == signer)

private def without (signer : Recipient) (entries : Plan) : Plan :=
  entries.filter fun e => e.recipient != signer

/-- Pull only the signer's allocation into their own COIN account. -/
def claimTo (s : State) (signer destinationOwner now : Nat) : Option State :=
  if !s.closed && signer == destinationOwner &&
      decide (s.sealedAt ≤ now ∧ now < s.deadline ∧ 0 < due signer s.remaining) then
    some { s with remaining := without signer s.remaining
                  claimed := s.claimed + due signer s.remaining }
  else none

def claim (s : State) (signer now : Nat) : Option State :=
  claimTo s signer signer now

/-- A successful finalization records a single burn, including a zero balance
    if everyone claimed. Subsequent finalization calls are rejected. -/
def expire (s : State) (now : Nat) : Option State :=
  if !s.closed && decide (s.deadline ≤ now ∧ now < 2^64) then
    some { s with remaining := [], burned := s.burned + total s.remaining, closed := true }
  else none

theorem seal_conserved {n t d : Nat} {p : Plan} {s : State}
    (h : «seal» n p t d = some s) : conserved s := by
  unfold «seal» at h
  split at h
  · rename_i ok
    cases h
    have v := (Bool.and_eq_true_iff.mp ok).1
    unfold valid at v
    have eq := (Bool.and_eq_true_iff.mp v).2
    simpa [conserved] using eq
  · contradiction

private theorem split_total (r : Recipient) (p : Plan) :
    total (without r p) + due r p = total p := by
  induction p with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.recipient = r
    · simp [without, due, total, h] at ih ⊢
      omega
    · simp [without, due, total, h] at ih ⊢
      omega

theorem claimTo_conserved {s t : State} {r dest now : Nat}
    (hc : conserved s) (h : claimTo s r dest now = some t) : conserved t := by
  unfold claimTo at h
  split at h
  · cases h
    have eq := split_total r s.remaining
    unfold conserved at *
    dsimp only
    omega
  · contradiction

theorem claim_conserved {s t : State} {r now : Nat}
    (hc : conserved s) (h : claim s r now = some t) : conserved t :=
  claimTo_conserved hc h

theorem expire_conserved {s t : State} {now : Nat}
    (hc : conserved s) (h : expire s now = some t) : conserved t := by
  unfold expire at h
  split at h
  · cases h
    unfold conserved at *
    simp only [show total [] = 0 from rfl]
    omega
  · contradiction

theorem claim_authorized {s t : State} {r dest now : Nat}
    (h : claimTo s r dest now = some t) :
    dest = r ∧ s.sealedAt ≤ now ∧ now < s.deadline ∧
    0 < due r s.remaining ∧ t.claimed = s.claimed + due r s.remaining := by
  unfold claimTo at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    exact ⟨ok.1.2.symm, ok.2.1, ok.2.2.1, ok.2.2.2, rfl⟩
  · contradiction

private theorem due_without (r other : Recipient) (p : Plan) :
    due other (without r p) = if other = r then 0 else due other p := by
  induction p with
  | nil => simp [due, total, without]
  | cons e es ih =>
    by_cases h : other = r
    · subst other
      by_cases he : e.recipient = r <;> simp [due, total, without, he] at ih ⊢ <;> exact ih
    · by_cases he : e.recipient = other
      · simp [due, total, without, h, he] at ih ⊢
        exact ih
      · by_cases hr : e.recipient = r
        · simp [due, total, without, h, hr, Ne.symm h] at ih ⊢
          exact ih
        · simp [due, total, without, he, h, hr] at ih ⊢
          exact ih

/-- A successful claim consumes the full allocation and leaves every other
    recipient's entitlement unchanged. -/
theorem claim_effect {s t : State} {r dest now : Nat}
    (h : claimTo s r dest now = some t) (other : Recipient) :
    due other t.remaining = if other = r then 0 else due other s.remaining := by
  unfold claimTo at h
  split at h
  · cases h
    exact due_without r other _
  · contradiction

theorem no_double_claim {s t : State} {r now : Nat} (h : claim s r now = some t)
    (later : Nat) : claim t r later = none := by
  have zero : due r t.remaining = 0 := by simpa using claim_effect h r
  simp [claim, claimTo, zero]

theorem expired_balance {s t : State} {now : Nat}
    (h : expire s now = some t) :
    t.remaining = [] ∧ t.burned = s.burned + total s.remaining ∧ t.closed = true := by
  unfold expire at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

/-- Every successful sequence starting from a sealed state. A failed operation
    does not advance this history. -/
inductive History : State → State → Prop where
  | start (s : State) : History s s
  | paid {s t u : State} {r dest now : Nat} :
      History s t → claimTo t r dest now = some u → History s u
  | expired {s t u : State} {now : Nat} :
      History s t → expire t now = some u → History s u

theorem history_conserved {s t : State} (h : History s t) (hc : conserved s) :
    conserved t := by
  induction h with
  | start => exact hc
  | paid _ step ih => exact claimTo_conserved ih step
  | expired _ step ih => exact expire_conserved ih step

theorem history_immutable {s t : State} (h : History s t) :
    (t.supply, t.sealedAt, t.deadline, t.plan) = (s.supply, s.sealedAt, s.deadline, s.plan) := by
  induction h with
  | start => rfl
  | paid _ step ih =>
    unfold claimTo at step
    split at step
    · cases step
      exact ih
    · contradiction
  | expired _ step ih =>
    unfold expire at step
    split at step
    · cases step
      exact ih
    · contradiction

theorem history_preserves_zero {s t : State} {r : Recipient} (h : History s t)
    (zero : due r s.remaining = 0) : due r t.remaining = 0 := by
  induction h with
  | start => exact zero
  | paid _ step ih => simp [claim_effect step, ih]
  | expired _ step _ =>
    rw [(expired_balance step).1]
    rfl

/-- Another person's claim, a different destination or a burn cannot give
    an already paid recipient a second claim. -/
theorem no_double_claim_after {s t u : State} {r dest now : Nat}
    (h : claimTo s r dest now = some t) (history : History t u)
    (otherDest later : Nat) : claimTo u r otherDest later = none := by
  have zero : due r t.remaining = 0 := by simpa using claim_effect h r
  simp [claimTo, history_preserves_zero history zero]

end DecisionGov.Distribution
