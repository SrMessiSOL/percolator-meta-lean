import Percolator.DecisionHandlers

/-! Finite traces of successful opcode-table executions and stuttering steps. -/
set_option autoImplicit false
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.GovernanceModule (rows)

inductive Update (address : Address) (gov : Pubkey) : Chain → Chain → Prop where
  | other {a b : Chain} (frame : project gov b = project gov a) : Update address gov a b
  | reserve {a b : Chain} (k : Pubkey)
      (fresh : (a.acctOrEmpty k).data.size = 0)
      (blank : byteArrayReadU32 (b.acctOrEmpty k).data 0 = 0)
      (frame : ∀ x, x ≠ k → project gov b x = project gov a x) : Update address gov a b
  | handler {a b : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {calls : List CpiCall} (bounds : AgaveTxBounds a ms sg ix)
      (key : AddressChecked address gov a ms sg ix)
      (ran : RanCalling (CheckedDispatch.dispatchRows rows Err.invalidInstructionData) a ms sg ix gov b calls) :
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
  | handler bounds key ran => exact (handlerStep bounds key ran).1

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
    ``DecisionGov.History.vetoIsFinal, ``DecisionGov.History.handlerStep,
    ``DecisionGov.History.adapterGovernanceKeeps]
  for name in names do
    for ax in (← Lean.collectAxioms name) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo "Checked both governance rules and the opcode-table trace with standard axioms only."
