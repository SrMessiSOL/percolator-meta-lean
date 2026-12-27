import Percolator.DecisionAudit.Publish
import LeanSVM.Verify.DslAuto

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery Percolator.GovernanceModule Percolator.GovernanceModule.Decision
open LeanSVM.Verify.DslMultiWrite

private theorem byteAt {l : Nat} (x : Call) (offset : UInt64) :
    (argByteAt (l := l) offset).eval x = .ok (byteArrayRead x.ix offset.toNat) := rfl

private theorem pkAt {l : Nat} (x : Call) (offset : UInt64) :
    (argPubkeyAt (l := l) offset).eval x = .ok (byteArrayReadPubkey x.ix offset.toNat) := rfl

private theorem shared_read (x : Call) (l : Nat) (d : DecisionData) :
    (@readDecision l).eval x = .ok d ↔
      UInt64.ofNat x.ix.size = UInt64.ofNat l ∧ Approval x ∧ Message x l ∧ d = decoded x := by
  dsl_unpack readDecision
  simp only [requireKeyEqConst_eval_ok_iff, requirePubkeyFieldEqConst_eval_ok_iff, Key.get,
    byteAt, pkAt, Except.ok.injEq, exists_eq_left']
  rw [eq_comm (a := d)]
  simp only [Approval, Message, decoded, and_assoc]
  rfl

private theorem signer (x : Call) (i : Fin count) :
    ({signer := true} : AccountSpec (Fin count)).Sat x i ↔ x.signer i = true := by
  constructor
  · exact fun h => h.signer rfl
  · intro h; constructor <;> simp [OwnerReq.needsLamports, h]

private theorem record (x : Call) (i : Fin count) (size magic : UInt64) :
    ({minSize := size, exactSize := some size, magic := some (0, magic)} : AccountSpec (Fin count)).Sat x i ↔
      UInt64.ofNat (x.acct i).data.size = size ∧ byteArrayReadU64 (x.acct i).data 0 = magic := by
  constructor
  · exact fun h => ⟨h.exactSize size rfl, h.magic 0 magic rfl⟩
  · rintro ⟨sz, m⟩; constructor <;> simp [OwnerReq.needsLamports, sz, m]

private theorem approval_spec (x : Call) :
    ({minSize := 102, magic := some (0, 0x21358874bbbd5e1a)} : AccountSpec (Fin count)).Sat x approval ↔
      102 ≤ UInt64.ofNat (x.acct approval).data.size ∧
      byteArrayReadU64 (x.acct approval).data 0 = 0x21358874bbbd5e1a := by
  constructor
  · exact fun h => ⟨h.minSize (by change (102 : UInt64) > 0; decide), h.magic 0 0x21358874bbbd5e1a rfl⟩
  · rintro ⟨sz, m⟩; constructor <;> simp [OwnerReq.needsLamports, sz, m]

private theorem receipt_spec (x : Call) :
    ({writable := true, owner := .program, minSize := GovProposal.size,
      exactSize := some GovProposal.size} : AccountSpec (Fin count)).Sat x receipt ↔
      x.writable receipt ∧ (x.acct receipt).owner = x.pid ∧ (x.acct receipt).lamports ≠ 0 ∧
      UInt64.ofNat (x.acct receipt).data.size = 144 := by
  constructor
  · exact fun h => ⟨h.writable rfl, h.owner, h.lamports rfl, h.exactSize 144 rfl⟩
  · rintro ⟨w,o,l,sz⟩; constructor <;> simp [OwnerReq.needsLamports, GovProposal.size, w,o,l,sz]

theorem accounts_iff (x : Call) (size : UInt64) :
    (∀ p ∈ decisionSpecs size, p.2.Sat x p.1) ↔ Accounts x size := by
  simp only [decisionSpecs, List.forall_mem_cons]
  constructor
  · rintro ⟨vaultSig, ephemSig, m, a, t, r, _⟩
    obtain ⟨ms, mm⟩ := (record x market 354 0x21358874bbbd5e1a).mp m
    obtain ⟨asize, am⟩ := (approval_spec x).mp a
    obtain ⟨ts, tm⟩ := (record x txn size 0xcfa20e5164a2faa8).mp t
    exact ⟨(signer x vault).mp vaultSig, (signer x ephemeral).mp ephemSig, ms, mm, asize, am,
      ts, tm, (receipt_spec x).mp r⟩
  · rintro ⟨vaultSig, ephemSig, ms, mm, asize, am, ts, tm, r⟩
    exact ⟨(signer x vault).mpr vaultSig, (signer x ephemeral).mpr ephemSig,
      (record x market 354 0x21358874bbbd5e1a).mpr ⟨ms,mm⟩, (approval_spec x).mpr ⟨asize, am⟩,
      (record x txn size 0xcfa20e5164a2faa8).mpr ⟨ts,tm⟩, (receipt_spec x).mpr r, fun _ h => nomatch h⟩

theorem envelope_iff (x : Call) (size : UInt64) (l : Nat) (d : DecisionData) :
    ((∀ p ∈ decisionSpecs size, p.2.Sat x p.1) ∧ (@readDecision l).eval x = .ok d) ↔
      Envelope x size l ∧ d = decoded x := by
  rw [accounts_iff, shared_read]
  simp only [Envelope, and_assoc]

private theorem pk {l : Nat} (x : Call) (offset : UInt64) (bound : offset.toNat + 32 ≤ l)
    (limit : l ≤ 10240) :
    (argPubkey offset bound limit).eval x = .ok (byteArrayReadPubkey x.ix offset.toNat) := rfl

private theorem addRead (x : Call) (slot : UInt64) (v : NewTarget) :
    (addTargetHandler slot).toUpdateN.read.eval x = .ok v ↔
      Envelope x 424 82 ∧ (decoded x).op = ADD_TARGET ∧ byteArrayRead x.ix 49 ≤ 2 ∧
      byteArrayRead (x.acct txn).data 387 = byteArrayRead x.ix 49 ∧
      byteArrayReadPubkey (x.acct txn).data 388 = byteArrayReadPubkey x.ix 50 ∧
      byteArrayReadU32 (x.acct txn).data 420 = 0 ∧ v = expectedTarget x := by
  simp [VerifiedHandlerN.toUpdateN, guardedRead_eval_ok_iff, addTargetHandler]
  dsl_unpack addTargetHandler
  simp [byteAt, pk, requirePubkeyFieldEqConst_eval_ok_iff]
  constructor
  · rintro ⟨sat, d, read, op, kind, stored, program, tail, rfl⟩
    obtain ⟨base, rfl⟩ := (envelope_iff x 424 82 d).mp ⟨fun p hp => sat p.1 p.2 hp, read⟩
    exact ⟨base, op, kind, stored, program, tail, rfl⟩
  · rintro ⟨base, op, kind, stored, program, tail, rfl⟩
    obtain ⟨sat, read⟩ := (envelope_iff x 424 82 (decoded x)).mpr ⟨base, rfl⟩
    exact ⟨fun a b hab => sat (a, b) hab, _, read, op, kind, stored, program, tail, rfl⟩

theorem addTarget_read (x : Call) (slot : UInt64) (v : NewTarget)
    (h : (addTargetHandler slot).toUpdateN.read.eval x = .ok v) : v = expectedTarget x :=
  ((addRead x slot v).mp h).2.2.2.2.2.2

private theorem action_iff (d : DecisionData) (slot : UInt64) (op : d.op ≤ 2) :
    (decideAction d slot).eval = .ok () ↔ MayPublish d slot := by
  simp [decideAction, publishable, permits, Scalar.eval_ok_require, MayPublish, op, and_assoc]

theorem addTarget_iff (x : Call) (slot : UInt64) :
    (∃ t, (addTargetHandler slot).toUpdateN.read.eval x = .ok t ∧
      ((addTargetHandler slot).compute t slot).eval = .ok ()) ↔ AddTargetAllowed x slot := by
  constructor
  · rintro ⟨t, read, ran⟩
    obtain ⟨base, op, kind, stored, program, tail, rfl⟩ := (addRead x slot t).mp read
    exact ⟨base, op, kind, stored, program, tail, (action_iff (decoded x) slot (by rw [op]; decide)).mp ran⟩
  · rintro ⟨base, op, kind, stored, program, tail, ok⟩
    exact ⟨expectedTarget x, (addRead ..).mpr ⟨base, op, kind, stored, program, tail, rfl⟩,
      (action_iff (decoded x) slot (by rw [op]; decide)).mpr ok⟩

private theorem zero_target (p : Pubkey) :
    (p.w0 = 0 ∧ p.w1 = 0 ∧ p.w2 = 0 ∧ p.w3 = 0) ↔ p = Pubkey.zero := by
  cases p
  simp only [Pubkey.zero, Pubkey.mk.injEq]

private theorem parameterRead (x : Call) (slot : UInt64) (v : DecisionData) :
    (parameterHandler slot).toUpdateN.read.eval x = .ok v ↔
      Envelope x 391 49 ∧ byteArrayReadU32 (x.acct txn).data 387 = 0 ∧
      ((decoded x).op = SET_WEIGHT ∨ ((decoded x).op = SET_RATE ∧ (decoded x).target = Pubkey.zero)) ∧
      v = decoded x := by
  simp [VerifiedHandlerN.toUpdateN, guardedRead_eval_ok_iff, parameterHandler]
  dsl_unpack parameterHandler
  simp [and_assoc]
  constructor
  · rintro ⟨sat, d, read, tail, op, empty, rfl⟩
    obtain ⟨base, rfl⟩ := (envelope_iff x 391 49 d).mp ⟨fun p hp => sat p.1 p.2 hp, read⟩
    refine ⟨base, tail, ?_, rfl⟩
    rcases op with w|r
    · exact .inl w
    · exact .inr ⟨r, (zero_target _).mp (empty.resolve_left (not_not_intro r))⟩
  · rintro ⟨base, tail, op, rfl⟩
    obtain ⟨sat, read⟩ := (envelope_iff x 391 49 (decoded x)).mpr ⟨base, rfl⟩
    refine ⟨fun a b hab => sat (a, b) hab, _, read, tail, ?_, ?_, rfl⟩
    · exact op.imp_right And.left
    · rcases op with w|⟨_,z⟩
      · exact .inl (by rw [w]; decide)
      · exact .inr ((zero_target _).mpr z)

theorem parameter_read (x : Call) (slot : UInt64) (v : DecisionData)
    (h : (parameterHandler slot).toUpdateN.read.eval x = .ok v) : v = decoded x :=
  ((parameterRead x slot v).mp h).2.2.2

theorem parameter_iff (x : Call) (slot : UInt64) :
    (∃ v, (parameterHandler slot).toUpdateN.read.eval x = .ok v ∧
      ((parameterHandler slot).compute v slot).eval = .ok ()) ↔ ParameterAllowed x slot := by
  have bound (op : (decoded x).op = SET_WEIGHT ∨ ((decoded x).op = SET_RATE ∧ (decoded x).target = Pubkey.zero)) :
      (decoded x).op ≤ 2 := by
    rcases op with w|⟨r,_⟩
    · rw [w]; decide
    · rw [r]; decide
  constructor
  · rintro ⟨v, read, ran⟩
    obtain ⟨base, tail, op, rfl⟩ := (parameterRead x slot v).mp read
    exact ⟨base, tail, op, (action_iff (decoded x) slot (bound op)).mp ran⟩
  · rintro ⟨base, tail, op, ok⟩
    exact ⟨decoded x, (parameterRead ..).mpr ⟨base, tail, op, rfl⟩,
      (action_iff (decoded x) slot (bound op)).mpr ok⟩

end DecisionGov.Promises
