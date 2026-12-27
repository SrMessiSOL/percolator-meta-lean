import Percolator.GovernanceModule
import LeanSVM.Verify.DslAuto

namespace Percolator.GovernanceModule
open LeanSVM LeanSVM.Verify

set_option maxHeartbeats 4000000

theorem addTargetHandler_safe (now : UInt64) : (addTargetHandler now).toUpdateN.Safe := by
  dsl_safe addTargetHandler now

theorem addTargetHandler_bounded (now : UInt64) : (addTargetHandler now).toUpdateN.Bounded := by
  dsl_bounded addTargetHandler now

theorem parameterHandler_safe (now : UInt64) : (parameterHandler now).toUpdateN.Safe := by
  dsl_safe parameterHandler now

theorem parameterHandler_bounded (now : UInt64) : (parameterHandler now).toUpdateN.Bounded := by
  dsl_bounded parameterHandler now

theorem revokeHandler_safe (now : UInt64) : (revokeHandler now).toUpdateN.Safe := by
  dsl_safe revokeHandler now

theorem revokeHandler_bounded (now : UInt64) : (revokeHandler now).toUpdateN.Bounded := by
  dsl_bounded revokeHandler now

#print axioms addTargetHandler_safe
#print axioms addTargetHandler_bounded
#print axioms parameterHandler_safe
#print axioms parameterHandler_bounded
#print axioms revokeHandler_safe
#print axioms revokeHandler_bounded

end Percolator.GovernanceModule
