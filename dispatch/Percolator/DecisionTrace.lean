import Percolator.DecisionEffects

/-! Finite traces of the decoded dispatch adapter at the account boundary. -/
set_option autoImplicit false
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.GovernanceModule (DecisionData VetoData NewTarget
  addTargetHandler parameterHandler revokeHandler)

inductive Update (address : Address) (gov : Pubkey) : Chain → Chain → Prop where
  | other {a b : Chain} (frame : project gov b = project gov a) : Update address gov a b
  | reserve {a b : Chain} (k : Pubkey)
      (fresh : (a.acctOrEmpty k).data.size = 0)
      (blank : byteArrayReadU32 (b.acctOrEmpty k).data 0 = 0)
      (frame : ∀ x, x ≠ k → project gov b x = project gov a x) : Update address gov a b
  | target {a b : Chain} {k : Pubkey} (t : NewTarget) (slot : UInt64)
      (input : PublishInput address a k t.decision)
      (ok : ((addTargetHandler slot).compute t slot).eval = .ok ())
      (effect : WriteAt gov k a b ((addTargetHandler slot).fields 0 t slot ())) :
      Update address gov a b
  | parameter {a b : Chain} {k : Pubkey} (d : DecisionData) (slot : UInt64)
      (input : PublishInput address a k d)
      (ok : ((parameterHandler slot).compute d slot).eval = .ok ())
      (effect : WriteAt gov k a b ((parameterHandler slot).fields 0 d slot ())) :
      Update address gov a b
  | veto {a b : Chain} {k : Pubkey} (v : VetoData) (slot : UInt64)
      (input : VetoInput gov k a v)
      (ok : ((revokeHandler slot).compute v slot).eval = .ok ())
      (effect : WriteAt gov k a b ((revokeHandler slot).fields 0 v slot ())) :
      Update address gov a b

inductive Run (address : Address) (gov : Pubkey) : Chain → Chain → Prop where
  | start (a : Chain) : Run address gov a a
  | append {a b c : Chain} : Run address gov a b → Update address gov b c → Run address gov a c

variable {address : Address} {gov : Pubkey} {a b c : Chain}

theorem updateStep (h : Update address gov a b) : Step address (project gov a) (project gov b) := by
  cases h with
  | other frame => rw [frame]; exact .unchanged _
  | reserve k fresh blank frame =>
    have absent : ¬ IsGovProposal a gov k := by
      intro live
      exact absurd (fresh.symm.trans live.2.2.1) (by decide)
    have empty : ¬ IsGovProposal b gov k := by
      intro live
      exact absurd (blank.symm.trans live.2.2.2) (by decide)
    have eq : project gov b = project gov a := by
      funext x
      by_cases e : x = k
      · subst x
        simp [project, absent, empty]
      · exact frame x e
    rw [eq]
    exact .unchanged _
  | target t slot input ok effect => exact targetStep t slot input ok effect
  | parameter d slot input ok effect => exact parameterStep d slot input ok effect
  | veto v slot input ok effect => exact vetoStep address v slot input ok effect

theorem runLeads (h : Run address gov a b) : Leads address (project gov a) (project gov b) := by
  induction h with
  | start => exact .refl _
  | append _ step ih => exact .next ih (updateStep step)

/-- At any two ordered points in a run starting with a fresh program,
    the exact two fields of the pinned consumer contract hold. -/
theorem adapterGovernanceKeeps (empty : ∀ k, ¬ IsGovProposal a gov k)
    (prefixRun : Run address gov a b) (suffixRun : Run address gov b c) :
    Percolator.Incentives.GovernanceKeeps gov b c := by
  have start : project gov a = (fun _ => none) := by
    funext k
    simp [project, empty k]
  have reached := runLeads prefixRun
  rw [start] at reached
  exact governanceKeeps reached (runLeads suffixRun)

#print axioms adapterGovernanceKeeps
end DecisionGov.History

open Lean in
run_cmd do
  let names := [``DecisionGov.History.oneProposalPerNumber, ``DecisionGov.History.whatPassedStays,
    ``DecisionGov.History.vetoIsFinal, ``DecisionGov.History.adapterGovernanceKeeps]
  for name in names do
    for ax in (← Lean.collectAxioms name) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo "Checked both governance rules and the decoded handler trace with standard axioms only."
