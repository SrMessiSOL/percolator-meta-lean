import Percolator.DecisionAudit.Veto
import Percolator.DecisionTheorems.Publish
import LeanSVM.Verify.DslAuto

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
namespace DecisionGov.Promises.Veto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPubkeyQuery Percolator.GovernanceModule Decision

/-- Both directions at the guarded Handler boundary. -/
theorem whoCan (x : Call) (slot : UInt64) :
    (∃ v, (revokeHandler slot).toUpdateN.read.eval x = .ok v ∧
      ((revokeHandler slot).compute v slot).eval = .ok ()) ↔ Allowed x slot := by
  simp [VerifiedHandlerN.toUpdateN, guardedRead_eval_ok_iff, revokeHandler]
  dsl_unpack revokeHandler
  simp [requireKeyEqConst_eval_ok_iff, Key.get, revocable, and_assoc]
  constructor
  · rintro ⟨sat, v, ⟨d, read, op, tail, magic, realm, target, rfl⟩, ok⟩
    obtain ⟨base, rfl⟩ := (envelope_iff x 391 49 d).mp ⟨fun p hp => sat p.1 p.2 hp, read⟩
    exact ⟨base, op, tail, magic, realm, target, ok⟩
  · rintro ⟨base, op, tail, magic, realm, target, ok⟩
    obtain ⟨sat, read⟩ := (envelope_iff x 391 49 (decoded x)).mpr ⟨base, rfl⟩
    exact ⟨fun a b hab => sat (a, b) hab, _, ⟨_, read, op, tail, magic, realm, target, rfl⟩, ok⟩

/-- The header used for the masked write and the referenced number are read
    from the same receipt, before the veto changes its passed byte. -/
theorem readPrior (x : Call) (slot : UInt64) (v : VetoData)
    (read : (revokeHandler slot).toUpdateN.read.eval x = .ok v) :
    v.decision.previous = byteArrayReadU64 (x.acct receipt).data 0 ∧
    v.prior = byteArrayReadU64 (x.acct receipt).data 40 := by
  simp [VerifiedHandlerN.toUpdateN, guardedRead_eval_ok_iff, revokeHandler] at read
  dsl_unpack revokeHandler at read
  obtain ⟨sat, d, shared, _, _, _, _, _, rfl⟩ := read
  obtain ⟨_, rfl⟩ := (envelope_iff x 391 49 d).mp ⟨fun p hp => sat p.1 p.2 hp, shared⟩
  exact ⟨rfl, rfl⟩

end DecisionGov.Promises.Veto
