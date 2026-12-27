import Percolator.GovernanceModule
import LeanSVM.Verify.PromiseWords

set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- The only successful three-account call is a 41-byte reservation (opcode 4).
    Every other success runs the decision table on the authenticated state. -/
def RequiresAuthentication : Prop := ∀ op, ∀ d : Attempt dispatch op 0, d.ok →
  (d.metas.length = 3 ∧ op = 4 ∧ d.ix.size = 41) ∨
  (d.metas.length ≠ 3 ∧ ∃ checked post, authenticate ACC_MEM_LO d.start = .ok () checked ∧
    decisions ACC_MEM_LO checked = .ok () post ∧ EndAccepted d.c d.metas d.sg d.pid post)

end DecisionGov.Promises
