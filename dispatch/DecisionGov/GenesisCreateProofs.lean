import DecisionGov.GenesisCreate
import LeanSVM.Verify.DslAuto

/-! Handler proofs for the pre-CPI checks and post-CPI writes. PDA
    derivation, duplicate resolution and the System calls are outside
    the update model. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify

theorem init_safe (delay start : UInt64) : (initHandler delay start).toUpdateN.Safe := by
  dsl_safe initHandler delay start

theorem init_bounded (delay start : UInt64) : (initHandler delay start).toUpdateN.Bounded := by
  dsl_bounded initHandler delay start

theorem config_write_safe (delay start : UInt64) (bump : UInt8) :
    (writeConfig delay start bump).toUpdateN.Safe := by
  dsl_safe writeConfig delay start bump

theorem config_write_bounded (delay start : UInt64) (bump : UInt8) :
    (writeConfig delay start bump).toUpdateN.Bounded := by
  dsl_bounded writeConfig delay start bump

theorem register_safe (now : UInt64) : (registerHandler now).toUpdateN.Safe := by
  dsl_safe registerHandler now

theorem register_bounded (now : UInt64) : (registerHandler now).toUpdateN.Bounded := by
  dsl_bounded registerHandler now

theorem proposal_write_safe (s : Snapshot) : (writeProposal s).toUpdateN.Safe := by
  dsl_safe writeProposal s

theorem proposal_write_bounded (s : Snapshot) : (writeProposal s).toUpdateN.Bounded := by
  dsl_bounded writeProposal s

end DecisionGov.GenesisVote
