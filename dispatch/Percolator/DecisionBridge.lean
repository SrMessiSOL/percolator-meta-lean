import Percolator.DecisionContract
import Percolator.DecisionHistory

/-!
The consumer's governance contract in Percolator.Incentives.Proofs.TargetOnce
only inspects proposal records at the two ends of a history. Project those
records with the consumer's own predicates and decoder. The theorem is
conditional on reachability and transitions of this projection. Establishing
those premises for every compiled instruction is a separate refinement task.
-/
set_option autoImplicit false

namespace DecisionGov.History

open LeanSVM LeanSVM.Verify Percolator.Incentives

private instance (c : Chain) (gov k : Pubkey) : Decidable (IsGovProposal c gov k) := by
  unfold IsGovProposal IsRecord
  infer_instance

/-- Only live, program-owned records of the right size and tag enter the book. -/
def project (gov : Pubkey) (c : Chain) : Book :=
  fun k => if IsGovProposal c gov k then some (govProposalAt c k) else none

theorem project_some {gov k : Pubkey} {c : Chain} {p : GovProposal} :
    project gov c k = some p ↔ IsGovProposal c gov k ∧ govProposalAt c k = p := by
  by_cases live : IsGovProposal c gov k <;> simp [project, live]

private theorem sameProposal {p q : GovProposal} (step : Continues p q) :
    SameProposal p q := by
  rcases step with rfl | ⟨passed, kind, rfl⟩
  · exact ⟨rfl, UInt64.le_refl _, Or.inl rfl⟩
  · refine ⟨rfl, UInt64.le_refl _, Or.inr (Or.inr ⟨?_, rfl, ?_⟩)⟩
    · rw [passed]
      decide
    · intro veto
      rw [veto] at kind
      exact absurd kind (by decide)

/-- Number uniqueness and permanent receipts in the decision history imply
    both rules used by the upstream Incentives consumer. -/
theorem governanceKeeps {address : Address} {gov : Pubkey} {c c' : Chain}
    (r : DecisionGov.History.Reached address (project gov c))
    (l : Leads address (project gov c) (project gov c')) :
    Percolator.Incentives.GovernanceKeeps gov c c' := by
  constructor
  · intro k k' live live' realm number
    obtain ⟨eq, step⟩ := oneProposalPerNumber r l
      (project_some.mpr ⟨live, rfl⟩) (project_some.mpr ⟨live', rfl⟩) realm number
    exact ⟨eq, sameProposal step⟩
  · intro k live _ _
    obtain ⟨q, found, step⟩ := whatPassedStays r l (project_some.mpr ⟨live, rfl⟩)
    obtain ⟨live', rfl⟩ := project_some.mp found
    exact ⟨live', sameProposal step⟩

#print axioms project_some
#print axioms governanceKeeps

end DecisionGov.History
