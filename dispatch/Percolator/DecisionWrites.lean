import Percolator.DecisionHistory
import Percolator.GovernanceModule
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslSubWordAndSize

/-! Match the actual DSL writes to the pinned consumer's typed record operations. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.Incentives
open LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule (DecisionData VetoData NewTarget publish
  addTargetHandler parameterHandler revokeHandler decideAction)

def published (d : DecisionData) (kind : UInt8) (program : Pubkey) (slot : UInt64) :=
  decision d.dao d.number d.op kind d.target program d.value slot

theorem publishWords (d : DecisionData) (kind : UInt8) (program : Pubkey) (slot : UInt64) :
    (publish d kind program slot).words = (GovProposal.init (published d kind program slot)).words := by
  simp [publish, GovProposal.init, GovProposal.set, GovProposal.Put.writes, published, decision] <;> rfl

theorem targetWords (t : NewTarget) (slot : UInt64) :
    ((addTargetHandler slot).fields 0 t slot ()).words =
      (GovProposal.init (published t.decision t.kind t.program slot)).words :=
  publishWords t.decision t.kind t.program slot

theorem parameterWords (d : DecisionData) (slot : UInt64) :
    ((parameterHandler slot).fields 0 d slot ()).words =
      (GovProposal.init (published d 0 ⟨0,0,0,0⟩ slot)).words :=
  publishWords d 0 ⟨0,0,0,0⟩ slot

/-- A veto changes only the `passed` byte of the receipt, including when the pad is nonzero. -/
theorem vetoReadBack (v : VetoData) (d : ByteArray) (slot : UInt64)
    (prev : v.decision.previous = byteArrayReadU64 d 0) (size : d.size = 144) :
    GovProposal.readBytes (DslLifecycle.applyWordsBytes d ((revokeHandler slot).fields 0 v slot ()).words) =
      { GovProposal.readBytes d with passed := 2 } := by
  change GovProposal.readBytes
    (patch d 0 (u64ToLeBytes (patchWordU8 v.decision.previous (UInt64.ofNat 4) 2))) = _
  rw [prev]
  have fits : 0 + 8 ≤ d.size := by omega
  simp (disch := first | assumption | decide) only [GovProposal.readBytes, patchU8_byte d 0 4 2 fits (by decide),
    putU8_preserves_other_u32, putU8_preserves_other_u64, putU8_preserves_other_pubkey]
  simp [GovProposal.passedOff, GovProposal.actionKindOff, GovProposal.targetKindOff, GovProposal.padOff]

theorem actionAccepted (d : DecisionData) (slot : UInt64)
    (ok : (decideAction d slot).eval = .ok ()) :
    publishable d.result d.status d.op d.number d.previous d.value slot d.expiry = true := by
  dsl_unpack decideAction at ok
  exact ok

theorem vetoAccepted (v : VetoData) (slot : UInt64)
    (ok : ((revokeHandler slot).compute v slot).eval = .ok ()) :
    revocable v.decision.result v.decision.status v.decision.number v.passed v.kind v.prior
      v.decision.value slot v.decision.expiry = true := by
  dsl_unpack revokeHandler at ok
  exact ok

#print axioms targetWords
#print axioms parameterWords
#print axioms vetoReadBack
#print axioms actionAccepted
#print axioms vetoAccepted
end DecisionGov.History
