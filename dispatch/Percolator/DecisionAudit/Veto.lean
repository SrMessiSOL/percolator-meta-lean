import Percolator.DecisionAudit.Publish

set_option autoImplicit false
namespace DecisionGov.Promises.Veto
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.GovernanceModule.Decision

/-- A subsequent passed decision can veto a passed action of its own DAO.
    The signed message must identify the old receipt by key and by number.
    The expiry slot itself is too late. -/
def Allowed (x : Call) (slot : UInt64) : Prop :=
  let d := decoded x
  let p := (x.acct receipt).data
  let prior := byteArrayReadU64 p 40
  Envelope x 391 49 ∧ d.op = VETO ∧ byteArrayReadU32 (x.acct txn).data 387 = 0 ∧
  byteArrayReadU32 p 0 = GOV_PROP_MAGIC ∧ byteArrayReadPubkey p 8 = d.dao ∧
  x.key receipt = d.target ∧ d.result = 2 ∧ d.status = 3 ∧
  byteArrayRead p 4 = 1 ∧ byteArrayRead p 5 ≤ 2 ∧
  prior ≠ 0 ∧ prior = d.value ∧ prior < d.number.toUInt64 ∧ slot < d.expiry

end DecisionGov.Promises.Veto
