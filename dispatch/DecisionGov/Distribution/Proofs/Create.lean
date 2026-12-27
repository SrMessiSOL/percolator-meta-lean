import DecisionGov.Distribution.Audit.Create
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslLifecycle

/-! The gates below are the pre-allocation Handler checks, including their
    account specs. The record effects read back the actual Handler writes.
    The signed replay checks the surrounding shell and System calls. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace DecisionGov.Distribution
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite Audit

theorem init_safe (window supply : UInt64) : (initHandler window supply).toUpdateN.Safe := by
  dsl_safe initHandler window supply

theorem init_bounded (window supply : UInt64) : (initHandler window supply).toUpdateN.Bounded := by
  dsl_bounded initHandler window supply

theorem writeConfig_safe (window supply : UInt64) (bump : UInt8) :
    (writeConfig window supply bump).toUpdateN.Safe := by
  dsl_safe writeConfig window supply bump

theorem writeConfig_bounded (window supply : UInt64) (bump : UInt8) :
    (writeConfig window supply bump).toUpdateN.Bounded := by
  dsl_bounded writeConfig window supply bump

theorem create_safe (id : UInt64) (capacity : UInt32) : (createHandler id capacity).toUpdateN.Safe := by
  dsl_safe createHandler id capacity

theorem create_bounded (id : UInt64) (capacity : UInt32) : (createHandler id capacity).toUpdateN.Bounded := by
  dsl_bounded createHandler id capacity

theorem writeProposal_safe (id : UInt64) (capacity : UInt32) : (writeProposal id capacity).toUpdateN.Safe := by
  dsl_safe writeProposal id capacity

theorem writeProposal_bounded (id : UInt64) (capacity : UInt32) :
    (writeProposal id capacity).toUpdateN.Bounded := by
  dsl_bounded writeProposal id capacity

section
variable {ι : Type} (x : Inputs ι) (i : ι)

private theorem signer_iff : ({signer := true} : AccountSpec ι).Sat x i ↔ x.signer i = true := by
  constructor
  · exact fun h => h.signer rfl
  · intro h; constructor <;> simp [OwnerReq.needsLamports, h]

private theorem empty_iff :
    ({writable := true, exactSize := some 0} : AccountSpec ι).Sat x i ↔
      x.writable i = true ∧ UInt64.ofNat (x.acct i).data.size = 0 := by
  constructor
  · exact fun h => ⟨h.writable rfl, h.exactSize 0 rfl⟩
  · rintro ⟨w, sz⟩; constructor <;> simp [OwnerReq.needsLamports, w, sz]

private theorem size_iff (n : UInt64) :
    ({minSize := n, exactSize := some n} : AccountSpec ι).Sat x i ↔
      UInt64.ofNat (x.acct i).data.size = n := by
  constructor
  · exact fun h => h.exactSize n rfl
  · intro h; constructor <;> simp [OwnerReq.needsLamports, h]

private theorem config_iff :
    ({owner := .program, minSize := 168, magic := some (0, 0x3147464354534944)} : AccountSpec ι).Sat x i ↔
      (x.acct i).owner = x.pid ∧ (x.acct i).lamports ≠ 0 ∧ 168 ≤ UInt64.ofNat (x.acct i).data.size ∧
      byteArrayReadU64 (x.acct i).data 0 = 0x3147464354534944 := by
  constructor
  · exact fun h => ⟨h.owner, h.lamports rfl, h.minSize (by change (168 : UInt64) > 0; decide), h.magic 0 _ rfl⟩
  · rintro ⟨o, l, sz, m⟩; constructor <;> simp [OwnerReq.needsLamports, o, l, sz, m]

end

theorem init_whoCan (x : Inputs (Fin InitAccounts.count)) (window supply : UInt64) :
    (∃ a, (initHandler window supply).toUpdateN.read.eval x = .ok a ∧
      ((initHandler window supply).compute a 0).eval = .ok ()) ↔ InitAllowed x window supply := by
  simp [VerifiedHandlerN.toUpdateN, guardedRead_eval_ok_iff, initHandler, InitAllowed]
  dsl_unpack initHandler
  simp [signer_iff, empty_iff, size_iff, requireKeyIsZero_eval_ok_iff,
    requireKeyEqConst_eval_ok_iff, Key.get, and_assoc]

theorem create_whoCan (x : Inputs (Fin CreateAccounts.count)) (id : UInt64) (capacity : UInt32) :
    (∃ a, (createHandler id capacity).toUpdateN.read.eval x = .ok a ∧
      ((createHandler id capacity).compute a 0).eval = .ok ()) ↔ CreateAllowed x capacity := by
  simp [VerifiedHandlerN.toUpdateN, guardedRead_eval_ok_iff, createHandler, CreateAllowed]
  dsl_unpack createHandler
  simp [signer_iff, config_iff, empty_iff, requirePubkeyFieldIsZero_eval_ok_iff, and_assoc]

theorem init_effect (x : Inputs (Fin InitAccounts.count)) (window supply : UInt64) (bump : UInt8)
    (d : ByteArray) (sz : d.size = 168) (keys : Pubkey × Pubkey × Pubkey)
    (read : (writeConfig window supply bump).read.eval x = .ok keys) :
    InitEffect x window supply bump (DslLifecycle.applyWordsBytes d
      ((writeConfig window supply bump).fields 0 keys 0 ()).words) := by
  dsl_unpack writeConfig at read
  subst keys
  simp only [InitEffect, writeConfig, DslLifecycle.applyWordsBytes, Writes.put, Writes.nil,
    putPubkey, UInt64.reduceAdd, UInt64.reduceToNat]
  dsl_read_back
  simp [sz]

theorem create_effect (x : Inputs (Fin CreateAccounts.count)) (id : UInt64) (capacity : UInt32)
    (d : ByteArray) (sz : d.size = 104) (keys : Pubkey × Pubkey)
    (read : (writeProposal id capacity).read.eval x = .ok keys) :
    CreateEffect x id capacity (DslLifecycle.applyWordsBytes d
      ((writeProposal id capacity).fields 0 keys 0 ()).words) := by
  dsl_unpack writeProposal at read
  subst keys
  simp only [CreateEffect, writeProposal, DslLifecycle.applyWordsBytes, Writes.put, Writes.nil,
    putPubkey, UInt64.reduceAdd, UInt64.reduceToNat]
  dsl_read_back
  simp [sz]

/-- For every supported Rent sysvar (effective rate up to 2^39 times
    the 2x exemption multiplier), the full reservation fits without wrapping. -/
theorem finalRent_exact (emptyRent : UInt64) (capacity : UInt32) (rate : Nat)
    (price : emptyRent.toNat = 128 * rate) (rateBound : rate ≤ 2^40)
    (cap : capacity ≤ 10000) :
    (finalRent emptyRent capacity).toNat = rate * (128 + 104 + 40 * capacity.toNat) := by
  have capNat : capacity.toNat ≤ 10000 := cap
  have full := Nat.mul_le_mul rateBound (show 232 + 40 * capacity.toNat ≤ 400232 by omega)
  simp [finalRent, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_add, price]
  exact Nat.lt_of_le_of_lt full (by decide)

end DecisionGov.Distribution
