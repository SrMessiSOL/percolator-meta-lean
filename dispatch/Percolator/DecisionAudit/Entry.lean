import Percolator.GovernanceModule
import LeanSVM.Verify.PromiseWords

set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- Every successful call outside the three-account reservation path must
    first pass the actual address checks. The decision runs on the resulting
    state and Solana must accept its changes. Includes arbitrary opcodes. -/
def RequiresAuthentication : Prop := ∀ op, ∀ d : Attempt dispatch op 0,
  d.metas.length ≠ 3 → d.ok →
  ∃ checked post, authenticate ACC_MEM_LO d.start = .ok () checked ∧
    decisions ACC_MEM_LO checked = .ok () post ∧ EndAccepted d.c d.metas d.sg d.pid post

end DecisionGov.Promises
