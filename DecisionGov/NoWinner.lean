import DecisionGov.Election

/-!
A single Genesis election whose trigger interval elapsed without a seal.
The external slot may already be at the cutoff even if the last recorded
action was much earlier. History tracks this clock separately. Claims and
burns must use the award returned by Election.trigger. A new election,
program upgrades and any independent authority over the vault are outside
this model. See percolator-meta@d1a147cc, genesis-vote/src/lib.rs:1373-1395
and distribution/src/lib.rs:706-720,781-799.
-/
set_option autoImplicit false

namespace DecisionGov.NoWinner
open Election

/-- There is no claim deadline until the trigger seals an allocation. -/
def claim (s : State) (now signer destination : Nat) : Option Distribution.State :=
  s.award.bind fun a => Distribution.claimTo a signer destination now

def burn (s : State) (now : Nat) : Option Distribution.State :=
  s.award.bind fun a => Distribution.expire a now

/-- Every post-initialization operation for this election and its distribution. -/
inductive Action where
  | register (signer creator id : Nat) (entries : Distribution.Plan)
  | deposit (owner amount : Nat)
  | back (owner id nonce principal : Nat)
  | retract (owner id nonce : Nat)
  | withdraw (owner amount : Nat)
  | retire (owner : Nat) (resolvedEmpty : Bool)
  | trigger (id : Nat)
  | claim (signer destination : Nat)
  | burn

def step (s : State) (now : Nat) : Action → Option State
  | .register signer creator id entries => register s now signer creator id entries
  | .deposit owner amount => deposit s now owner amount
  | .back owner id nonce principal => back s now owner id nonce principal
  | .retract owner id nonce => retract s now owner id nonce
  | .withdraw owner amount => withdraw s now owner amount
  | .retire owner resolvedEmpty => retire s now owner resolvedEmpty
  | .trigger id => trigger s now id
  | .claim signer destination =>
    (claim s now signer destination).map fun a => { s with clock := now, award := some a }
  | .burn => (burn s now).map fun a => { s with clock := now, award := some a }

/-- Rejected instructions leave the old state intact. Slots never go backwards. -/
inductive History (first : State) (startSlot : Nat) : State → Nat → Prop where
  | start : History first startSlot first startSlot
  | advance {s : State} {t now : Nat} (past : History first startSlot s t)
      (monotone : t ≤ now) (op : Action) :
      History first startSlot ((step s now op).getD s) now

def unsealed (s : State) : Prop := s.winner = none ∧ s.award = none

theorem trigger_closed {s : State} {now : Nat} (ended : s.triggerEnd ≤ now) (id : Nat) :
    trigger s now id = none := by
  have no : ¬eligible s now id := fun ok => Nat.not_lt_of_le ended ok.2.2.1
  simp [trigger, no]

theorem no_claim_or_burn {s : State} (openVault : unsealed s) (now signer dest : Nat) :
    claim s now signer dest = none ∧ burn s now = none := by
  simp [claim, burn, openVault.2]

/-- Every accepted instruction preserves both the missing award and the
    original cutoff. Removing votes or principal cannot extend the window. -/
theorem step_preserves {s next : State} {now : Nat} {op : Action}
    (empty : unsealed s) (ended : s.triggerEnd ≤ now) (ok : step s now op = some next) :
    unsealed next ∧ next.triggerEnd = s.triggerEnd ∧ next.supply = s.supply := by
  cases op <;> simp only [step] at ok
  case trigger id =>
    rw [trigger_closed ended id] at ok
    contradiction
  case claim a b => simp [(no_claim_or_burn empty now a b).1] at ok
  case burn => simp [(no_claim_or_burn empty now 0 0).2] at ok
  case register | deposit =>
    first | unfold register at ok | unfold deposit at ok
    split at ok
    · cases ok
      exact ⟨empty, rfl, rfl⟩
    · contradiction
  case back | retire =>
    first | unfold back at ok | unfold retire at ok
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, f⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, g⟩ := Option.bind_eq_some_iff.mp f
    cases g
    exact ⟨empty, rfl, rfl⟩
  case retract | withdraw =>
    first | unfold retract at ok | unfold withdraw at ok
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, f⟩ := Option.bind_eq_some_iff.mp h
    cases f
    exact ⟨empty, rfl, rfl⟩

theorem history_preserves {first last : State} {t now : Nat}
    (empty : unsealed first) (ended : first.triggerEnd ≤ t) (past : History first t last now) :
    unsealed last ∧ last.triggerEnd = first.triggerEnd ∧ last.supply = first.supply ∧
      last.triggerEnd ≤ now := by
  induction past with
  | start => exact ⟨empty, rfl, rfl, ended⟩
  | @advance s prev slot _ mono op ih =>
    have late := Nat.le_trans ih.2.2.2 mono
    cases result : step s slot op with
    | none => exact ⟨ih.1, ih.2.1, ih.2.2.1, late⟩
    | some next =>
      obtain ⟨openNext, cutoff, supply⟩ := step_preserves ih.1 late result
      exact ⟨openNext, cutoff.trans ih.2.1, supply.trans ih.2.2.1, cutoff ▸ late⟩

theorem no_late_winner {first last : State} {t now : Nat}
    (empty : unsealed first) (ended : first.triggerEnd ≤ t) (past : History first t last now)
    (later id signer dest : Nat) (mono : now ≤ later) :
    last.winner = none ∧ last.award = none ∧ trigger last later id = none ∧
    claim last later signer dest = none ∧ burn last later = none := by
  obtain ⟨unwon, _, _, late⟩ := history_preserves empty ended past
  exact ⟨unwon.1, unwon.2, trigger_closed (Nat.le_trans late mono) id,
    no_claim_or_burn unwon later signer dest⟩

/-- A successful retraction permits any positive amount through the owner's
    full principal to be retired in that slot. This is a nominal accounting
    result for the refundable model, assuming the pool authorizes the exit. -/
theorem withdraw_after_retract {s t : State} {n o i c a : Nat} {p : Position}
    (before : s.positions.find? (fun x => x.owner == o) = some p)
    (retracted : retract s n o i c = some t) (pos : 0 < a) (bound : a ≤ p.principal) :
    (withdraw t n o a).isSome := by
  unfold retract at retracted
  obtain ⟨q, hq, step⟩ := Option.bind_eq_some_iff.mp retracted
  obtain ⟨_, hg, step⟩ := Option.bind_eq_some_iff.mp step
  change s.positions.find? (fun x => x.owner == o) = some q at hq
  rw [before] at hq
  cases hq
  have owner : p.owner = o := by simpa using List.find?_some before
  simp [guard] at hg
  have ht := hg.1
  change decide (s.clock ≤ n ∧ n < 2^64) = true at ht
  have range := (of_decide_eq_true ht).2
  cases step
  unfold withdraw
  simp only [Option.isSome_iff_exists, bind, Option.bind_eq_some_iff]
  refine ⟨_, { p with nonce := p.nonce + 1, choice := none, weight := 0 }, ?_, (), ?_, rfl⟩
  · apply List.find?_cons_of_pos
    exact beq_iff_eq.mpr owner
  · change guard ((decide (n ≤ n ∧ n < 2^64) && true && decide (0 < a) &&
      decide (a ≤ p.principal)) = true) = some ()
    simp [guard, pos, bound, range]

end DecisionGov.NoWinner
