import DecisionGov.Adapter

/-! Alternative producer for the pinned Percolator Incentives program.
    Select this root instead of the coin-voting module in a standalone build.
    The output ABI is shared. Instructions are authenticated Squads calls. -/
set_option autoImplicit false
namespace Percolator.GovernanceModule
open LeanSVM

def dispatch (input : Ptr) : SolanaM Unit :=
  DecisionGov.Adapter.entrypoint input

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.GovernanceModule
