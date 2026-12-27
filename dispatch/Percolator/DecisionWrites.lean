import Percolator.DecisionHistory
import Percolator.GovernanceModule

/-! Match the actual DSL writes to the pinned consumer's typed record operations. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.GovernanceModule (DecisionData VetoData NewTarget publish
  addTargetHandler parameterHandler revokeHandler decideAction)

/-- Little-endian first word of the consumer record. -/
def packed (p : GovProposal) : UInt64 :=
  p.magic.toUInt64 ||| p.passed.toUInt64 <<< 32 ||| p.actionKind.toUInt64 <<< 40 |||
    p.targetKind.toUInt64 <<< 48 ||| p.pad.toUInt64 <<< 56

def published (d : DecisionData) (kind : UInt8) (program : Pubkey) (slot : UInt64) :=
  decision d.dao d.number d.op kind d.target program d.value slot

private theorem passBits (op kind : UInt8) :
    ((0x0000000150525647 : UInt64) ||| op.toUInt64 <<< 40 ||| kind.toUInt64 <<< 48) =
    ((0x50525647 : UInt32).toUInt64 ||| (1 : UInt8).toUInt64 <<< 32 |||
      op.toUInt64 <<< 40 ||| kind.toUInt64 <<< 48 ||| (0 : UInt8).toUInt64 <<< 56) := by
  rw [show (0 : UInt8).toUInt64 <<< 56 = (0 : UInt64) by decide, UInt64.or_zero]
  rfl

theorem publishWords (d : DecisionData) (kind : UInt8) (program : Pubkey) (slot : UInt64) :
    (publish d kind program slot).words = (GovProposal.init (published d kind program slot)).words := by
  unfold publish
  rw [passBits]
  rfl

theorem targetWords (t : NewTarget) (slot : UInt64) :
    ((addTargetHandler slot).fields 0 t slot ()).words =
      (GovProposal.init (published t.decision t.kind t.program slot)).words :=
  publishWords t.decision t.kind t.program slot

theorem parameterWords (d : DecisionData) (slot : UInt64) :
    ((parameterHandler slot).fields 0 d slot ()).words =
      (GovProposal.init (published d 0 ⟨0,0,0,0⟩ slot)).words :=
  publishWords d 0 ⟨0,0,0,0⟩ slot

private theorem vetoBits (magic : UInt32) (passed op kind pad : UInt8) :
    (((magic.toUInt64 ||| passed.toUInt64 <<< 32 ||| op.toUInt64 <<< 40 |||
      kind.toUInt64 <<< 48 ||| pad.toUInt64 <<< 56) &&& (0xffffff00ffffffff : UInt64)) ||| (0x200000000 : UInt64)) =
    (magic.toUInt64 ||| (2 : UInt8).toUInt64 <<< 32 ||| op.toUInt64 <<< 40 |||
      kind.toUInt64 <<< 48 ||| pad.toUInt64 <<< 56) := by
  have mask : ∀ j : Fin 64,
      (0xffffff00ffffffff : UInt64).toBitVec.getLsbD j.val = decide (j.val < 32 ∨ 40 ≤ j.val) ∧
      (0x200000000 : UInt64).toBitVec.getLsbD j.val =
        ((2 : UInt8).toUInt64 <<< 32).toBitVec.getLsbD j.val := by decide
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨m, v⟩ := mask ⟨i, hi⟩
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  rw [m, v]
  have which : i < 32 ∨ (32 ≤ i ∧ i < 40) ∨ 40 ≤ i := by omega
  rcases which with h | h | h <;>
    simp (disch := omega) [BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

theorem vetoWords (v : VetoData) (p : GovProposal) (slot : UInt64)
    (prev : v.decision.previous = packed p) :
    ((revokeHandler slot).fields 0 v slot ()).words =
      (GovProposal.set [.word0 p.magic 2 p.actionKind p.targetKind p.pad]).words := by
  change [(0, (v.decision.previous &&& 0xffffff00ffffffff) ||| 0x200000000)] = _
  rw [prev, packed, vetoBits]
  rfl

theorem actionAccepted (d : DecisionData) (slot : UInt64)
    (ok : (decideAction d slot).eval = .ok ()) :
    publishable d.result d.status d.op d.number d.previous d.value slot d.expiry = true := by
  simpa [decideAction, Query.Scalar.require] using ok

theorem vetoAccepted (v : VetoData) (slot : UInt64)
    (ok : ((revokeHandler slot).compute v slot).eval = .ok ()) :
    revocable v.decision.result v.decision.status v.decision.number v.passed v.kind v.prior
      v.decision.value slot v.decision.expiry = true := by
  simpa [revokeHandler, Query.Scalar.require] using ok

#print axioms targetWords
#print axioms parameterWords
#print axioms vetoWords
#print axioms actionAccepted
#print axioms vetoAccepted
end DecisionGov.History
