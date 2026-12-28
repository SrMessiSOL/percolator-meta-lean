import Percolator.GovernanceModule
import Percolator.DecisionContract
import LeanSVM.Verify.PromiseHistory

set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- The deployed adapter keeps the consumer's two governance rules between
    any reached state and every later state, even within a transaction. -/
def GovernanceHistory : Prop :=
  ∀ (dep : Deployment) (c : Chain), Reached dispatch dep c →
    ∀ (entries : List TxEntry) (later : Chain), HistoryPath (EntryStep dep) c entries later →
      Percolator.Incentives.GovernanceKeeps dep.progId c later

end DecisionGov.Promises
