import DecisionGov.Policy
import Percolator.Incentives.Records

/-!
Decision receipts at the interface read by Incentives. A book contains just
GVRP accounts, so reserving a zero-filled PDA, a refusal or a transaction
that leaves these accounts alone is a stutter. We quantify over any fixed
address function. We do not assume it is injective or trust an external
ballot counter to be unique.
-/
set_option autoImplicit false
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.Incentives

abbrev Book := Pubkey → Option GovProposal
abbrev Address := Pubkey → UInt64 → Pubkey

def put (b : Book) (k : Pubkey) (p : GovProposal) : Book :=
  fun x => if x = k then some p else b x

/-- The publication gate reads the first word. A live record has a
    nonzero GVRP marker. Unknown non-records are conservatively treated
    as blank in this projection, even when the on-chain gate rejects them. -/
def occupied : Option GovProposal → UInt64
  | none => 0
  | some _ => 0x50525647

/-- Payload chosen by the authenticated proposal. We allow arbitrary
    payloads and ballot outcomes subject to the same policy gates. -/
def decision (realm : Pubkey) (id : UInt32) (op kind : UInt8)
    (key program : Pubkey) (value slot : UInt64) : GovProposal :=
  { magic := 0x50525647, passed := 1, actionKind := op, targetKind := kind,
    pad := 0, realm := realm, proposalId := id.toUInt64, targetKey := key,
    receiptProgram := program, newValue := value, votingEndSlot := slot,
    snapshotSupply := 0, yesVotes := 0 }

inductive Step (address : Address) : Book → Book → Prop where
  | unchanged (b : Book) : Step address b b
  | publish (b : Book) (k realm : Pubkey) (id : UInt32) (op kind : UInt8)
      (key program : Pubkey) (value slot expiry : UInt64) (result status : UInt8)
      (canonical : k = address realm id.toUInt64)
      (gate : publishable result status op id (occupied (b k)) value slot expiry = true) :
      Step address b (put b k (decision realm id op kind key program value slot))
  | veto (b : Book) (k : Pubkey) (p : GovProposal) (id : UInt32)
      (result status : UInt8) (refId slot expiry : UInt64)
      (before : b k = some p)
      (gate : revocable result status id p.passed p.actionKind p.proposalId refId slot expiry = true) :
      Step address b (put b k { p with passed := 2 })

/-- Arbitrarily many committed adapter transitions with interleavings. -/
inductive Leads (address : Address) : Book → Book → Prop where
  | refl (b : Book) : Leads address b b
  | next {a b c : Book} : Leads address a b → Step address b c → Leads address a c

def Reached (address : Address) (b : Book) : Prop :=
  Leads address (fun _ => none) b

def Canonical (address : Address) (b : Book) : Prop :=
  ∀ {k p}, b k = some p → k = address p.realm p.proposalId

private theorem vacant {r s op : UInt8} {id : UInt32} {old : Option GovProposal}
    {v t e : UInt64} (h : publishable r s op id (occupied old) v t e = true) :
    old = none := by
  have zero := (publication_fields h).2.2.2.2.1
  cases old with
  | none => rfl
  | some p => simp [occupied] at zero

private theorem canonicalStep {address : Address} {a b : Book}
    (first : Canonical address a) (step : Step address a b) :
    Canonical address b := by
  intro x q h
  cases step with
  | unchanged => exact first h
  | publish k realm id op kind key program value slot expiry result status canonical _ =>
    by_cases same : x = k
    · subst x
      simp [put] at h
      subst q
      exact canonical
    · exact first (by simpa [put, same] using h)
  | veto k p _ _ _ _ _ _ before _ =>
    by_cases same : x = k
    · subst x
      simp [put] at h
      subst q
      exact first (p := p) before
    · exact first (by simpa [put, same] using h)

private theorem canonicalLater {address : Address} {b b' : Book}
    (l : Leads address b b') (h : Canonical address b) : Canonical address b' := by
  induction l with
  | refl => exact h
  | next _ s ih => exact canonicalStep ih s

theorem reachedCanonical {address : Address} {b : Book} (r : Reached address b) :
    Canonical address b := by
  apply canonicalLater r
  intro k p h
  contradiction

/-- We prove the stronger form in which even the votes and padding never change. -/
def Continues (p q : GovProposal) : Prop :=
  q = p ∨ p.passed = 1 ∧ p.actionKind ≤ 2 ∧ q = { p with passed := 2 }

theorem Continues.trans {p q t : GovProposal} (h : Continues p q) (g : Continues q t) :
    Continues p t := by
  rcases h with rfl | ⟨one, kind, rfl⟩
  · exact g
  · rcases g with rfl | ⟨bad, _⟩
    · exact .inr ⟨one, kind, rfl⟩
    · change (2 : UInt8) = 1 at bad
      contradiction

private theorem staysStep {address : Address} {a b : Book}
    (s : Step address a b) {k : Pubkey} {p : GovProposal} (seen : a k = some p) :
    ∃ q, b k = some q ∧ Continues p q := by
  cases s with
  | unchanged => exact ⟨p, seen, .inl rfl⟩
  | publish x _ _ _ _ _ _ _ _ _ _ _ _ gate =>
    have other : k ≠ x := by
      intro eq
      rw [eq, vacant gate] at seen
      contradiction
    exact ⟨p, by simpa [put, other] using seen, .inl rfl⟩
  | veto x prior _ _ _ _ _ _ before gate =>
    by_cases eq : k = x
    · subst x
      have same := Option.some.inj (seen.symm.trans before)
      subst prior
      obtain ⟨_, _, one, kind, _⟩ := veto_fields gate
      exact ⟨{p with passed := 2}, by simp [put], .inr ⟨one, kind, rfl⟩⟩
    · exact ⟨p, by simpa [put, eq] using seen, .inl rfl⟩

theorem persists {address : Address} {b b' : Book} (l : Leads address b b')
    {k : Pubkey} {p : GovProposal} (a : b k = some p) :
    ∃ q, b' k = some q ∧ Continues p q := by
  induction l with
  | refl => exact ⟨p, a, .inl rfl⟩
  | next _ s ih =>
    obtain ⟨q, found, first⟩ := ih
    obtain ⟨t, last, second⟩ := staysStep s found
    exact ⟨t, last, first.trans second⟩

theorem whatPassedStays {address : Address} {b b' : Book}
    (_r : Reached address b) (l : Leads address b b')
    {k : Pubkey} {p : GovProposal} (a : b k = some p) :
    ∃ q, b' k = some q ∧ Continues p q := persists l a

theorem oneProposalPerNumber {address : Address} {b b' : Book}
    (r : Reached address b) (l : Leads address b b')
    {k k' : Pubkey} {p q : GovProposal} (a : b k = some p) (a' : b' k' = some q)
    (hr : p.realm = q.realm) (hn : p.proposalId = q.proposalId) :
    k = k' ∧ Continues p q := by
  have first : Canonical address b := reachedCanonical r
  have key := first a
  rw [hr, hn, ← canonicalLater l first a'] at key
  cases key
  obtain ⟨t, found, same⟩ := persists l a
  have eq := Option.some.inj (found.symm.trans a')
  cases eq
  exact ⟨rfl, same⟩

theorem vetoIsFinal {address : Address} {b b' : Book} (l : Leads address b b')
    {k : Pubkey} {p : GovProposal} (a : b k = some p) (v : p.passed = 2) :
    b' k = some p := by
  obtain ⟨q, found, rfl | ⟨bad, _⟩⟩ := persists l a
  · exact found
  · rw [v] at bad
    contradiction

#print axioms oneProposalPerNumber
#print axioms whatPassedStays
#print axioms vetoIsFinal
end DecisionGov.History
