import Percolator.DecisionTheorems.Calls
import Percolator.DecisionTheorems.Publish
import Percolator.DecisionTheorems.Veto

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule
open DecisionGov.History

theorem add_complete (d : Action ADD_TARGET) : Complete d := by
  refine complete d addTargetHandler addRow (addTargetHandler_safe _) (addTargetHandler_bounded _)
    (fun _ _ _ _ => rfl) 424 rfl rfl rfl (addTarget_iff ..) ?_ ?_
  · intro rule
    have a : AddTargetAllowed d.inputs d.c.slot := rule
    exact Nat.le_of_eq ((d.ix_size_iff 82 (by decide)).mp a.1.2.1).symm
  · intro v read size
    rw [addTarget_read _ _ _ read, targetWords]
    exact Percolator.Incentives.GovProposal.readBytes_init _ _ (Nat.le_of_eq size.symm)

theorem parameter_complete {op : UInt8} (d : Action op)
    (choice : op = SET_WEIGHT ∨ op = SET_RATE) (member : row op parameterHandler) : Complete d := by
  have gate : Rule op d.inputs d.c.slot = ParameterAllowed d.inputs d.c.slot := by
    rcases choice with rfl | rfl <;> rfl
  have expected : d.expected = proposal d.inputs d.c.slot 0 Pubkey.zero := by
    rcases choice with rfl | rfl <;> rfl
  refine complete d parameterHandler member (parameterHandler_safe _) (parameterHandler_bounded _)
    (fun _ _ _ _ => rfl) 391 rfl rfl rfl ?_ ?_ ?_
  · rw [gate]
    exact parameter_iff ..
  · rw [gate]
    intro a
    exact Nat.le_of_eq ((d.ix_size_iff 49 (by decide)).mp a.1.2.1).symm
  · intro v read size
    rw [parameter_read _ _ _ read, parameterWords, expected]
    exact Percolator.Incentives.GovProposal.readBytes_init _ _ (Nat.le_of_eq size.symm)

theorem veto_complete (d : Action VETO) : Complete d := by
  refine complete d revokeHandler vetoRow (revokeHandler_safe _) (revokeHandler_bounded _)
    (fun _ _ _ _ => rfl) 391 rfl rfl rfl (Veto.whoCan ..) ?_ ?_
  · intro rule
    have a : Veto.Allowed d.inputs d.c.slot := rule
    exact Nat.le_of_eq ((d.ix_size_iff 49 (by decide)).mp a.1.2.1).symm
  · intro v read size
    exact vetoReadBack v _ _ (Veto.readPrior _ _ _ read).1 size

theorem everyAction (op : UInt8) (supported : Supported op) (d : Action op) : Complete d := by
  rcases supported with rfl | rfl | rfl | rfl
  · exact add_complete d
  · exact parameter_complete d (.inl rfl) weightRow
  · exact parameter_complete d (.inr rfl) rateRow
  · exact veto_complete d

theorem whoCan : WhoCan := fun op s d => (everyAction op s d).1
theorem effect : Effect := fun op s d => (everyAction op s d).2

end DecisionGov.Promises
