import Percolator.DecisionBridge
import Percolator.DecisionWrites
import Percolator.Incentives.Proofs.Records

/-!
From a successful decoded DSL update to the two consumer rules.
The interface to the runtime is explicit: account selection, the canonical
address check, decoded input fields and the frame of the committed write.
This is not a theorem about the compiler, the external CPI or the validator.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.GovernanceModule (DecisionData VetoData NewTarget
  addTargetHandler parameterHandler revokeHandler decideAction)

/-- A single committed receipt update in the Solana account model. No facts
    about the new proposal's contents, tag, identity or status are assumed. -/
structure WriteAt (gov k : Pubkey) (c c' : Chain) (w : Writes) : Prop where
  size : (c.acctOrEmpty k).data.size = 144
  live : (c'.acctOrEmpty k).lamports ≠ 0
  owner : (c'.acctOrEmpty k).owner = gov
  length : (c'.acctOrEmpty k).data.size = 144
  data : (c'.acctOrEmpty k).data = DslLifecycle.applyWordsBytes (c.acctOrEmpty k).data w.words
  frame : ∀ x, x ≠ k → project gov c' x = project gov c x

variable {address : Address} {gov k : Pubkey} {c c' : Chain}

private theorem commit {w : Writes} (f : WriteAt gov k c c' w) (p : GovProposal)
    (tag : p.magic = 0x50525647)
    (reads : GovProposal.readBytes (DslLifecycle.applyWordsBytes (c.acctOrEmpty k).data w.words) = p) :
    project gov c' = put (project gov c) k p := by
  have got : govProposalAt c' k = p := by
    unfold govProposalAt
    rw [f.data]
    exact reads
  have live : IsGovProposal c' gov k := by
    refine ⟨f.live, f.owner, f.length, ?_⟩
    exact (congrArg GovProposal.magic got).trans tag
  funext x
  by_cases eq : x = k
  · subst x
    simp only [put, ite_true]
    exact project_some.mpr ⟨live, got⟩
  · simpa [put, eq] using f.frame x eq

/-- Publication uses the result of reading the actual old header, and the
    canonical key check on the incoming realm and number. -/
structure PublishInput (address : Address) (c : Chain) (k : Pubkey) (d : DecisionData) : Prop where
  key : k = address d.dao d.number.toUInt64
  header : d.previous = byteArrayReadU64 (c.acctOrEmpty k).data 0

private theorem publishStep {d : DecisionData} {slot : UInt64}
    (input : PublishInput address c k d)
    (ok : (decideAction d slot).eval = .ok ())
    (kind : UInt8) (program : Pubkey) {w : Writes} (f : WriteAt gov k c c' w)
    (words : w.words = (GovProposal.init (published d kind program slot)).words) :
    Step address (project gov c) (project gov c') := by
  have gate := actionAccepted d slot ok
  have zero := (publication_fields gate).2.2.2.2.1
  have absent : ¬IsGovProposal c gov k := by
    intro h
    have tag := h.2.2.2
    rw [byteArrayReadU32_eq_u64_toUInt32, ← input.header, zero] at tag
    exact absurd tag (by decide)
  have blank : project gov c k = none := by simp [project, absent]
  have after := commit f (published d kind program slot) rfl (by
    rw [words]
    exact GovProposal.readBytes_init _ _ (Nat.le_of_eq f.size.symm))
  rw [after]
  apply Step.publish _ _ _ _ _ _ _ _ _ _ d.expiry d.result d.status input.key
  rw [blank, occupied, ← zero]
  exact gate

theorem targetStep (t : NewTarget) (slot : UInt64)
    (input : PublishInput address c k t.decision)
    (ok : ((addTargetHandler slot).compute t slot).eval = .ok ())
    (f : WriteAt gov k c c' ((addTargetHandler slot).fields 0 t slot ())) :
    Step address (project gov c) (project gov c') :=
  publishStep input ok t.kind t.program f (targetWords t slot)

theorem parameterStep (d : DecisionData) (slot : UInt64)
    (input : PublishInput address c k d)
    (ok : ((parameterHandler slot).compute d slot).eval = .ok ())
    (f : WriteAt gov k c c' ((parameterHandler slot).fields 0 d slot ())) :
    Step address (project gov c) (project gov c') :=
  publishStep input ok 0 ⟨0,0,0,0⟩ f (parameterWords d slot)

structure VetoInput (gov k : Pubkey) (c : Chain) (v : VetoData) : Prop where
  live : IsGovProposal c gov k
  header : v.decision.previous = packed (govProposalAt c k)
  number : v.prior = (govProposalAt c k).proposalId
  passed : v.passed = (govProposalAt c k).passed
  kind : v.kind = (govProposalAt c k).actionKind

theorem vetoStep (address : Address) (v : VetoData) (slot : UInt64)
    (input : VetoInput gov k c v)
    (ok : ((revokeHandler slot).compute v slot).eval = .ok ())
    (f : WriteAt gov k c c' ((revokeHandler slot).fields 0 v slot ())) :
    Step address (project gov c) (project gov c') := by
  have gate := vetoAccepted v slot ok
  rw [input.number, input.passed, input.kind] at gate
  have before := project_some.mpr (And.intro input.live (Eq.refl (govProposalAt c k)))
  have tag : (govProposalAt c k).magic = 0x50525647 := input.live.2.2.2
  have after := commit f { (govProposalAt c k) with passed := 2 } tag (by
    rw [vetoWords _ _ _ input.header, GovProposal.readBytes_set _ _ (Nat.le_of_eq f.size.symm)]
    rfl)
  rw [after]
  exact Step.veto _ _ _ _ _ _ _ _ _ before gate

#print axioms targetStep
#print axioms parameterStep
#print axioms vetoStep
end DecisionGov.History
