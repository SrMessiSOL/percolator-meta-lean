import DecisionGov.Distribution.Audit.Allocation
import LeanSVM.Verify.DslAuto

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace DecisionGov.Distribution.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query DecisionGov.Distribution.Audit
open LeanSVM.Verify.DslPubkeyQuery Allocation

theorem seal_safe (slot : UInt64) : (sealHandler slot).toUpdateN.Safe := by
  dsl_safe sealHandler slot

theorem seal_bounded (slot : UInt64) : (sealHandler slot).toUpdateN.Bounded := by
  dsl_bounded sealHandler slot

theorem append_safe (batch : Batch) : (appendHandler batch).toUpdateN.Safe := by
  dsl_safe appendHandler batch

theorem append_bounded (batch : Batch) : (appendHandler batch).toUpdateN.Bounded := by
  dsl_bounded appendHandler batch

theorem seal_iff : SealOnlyIfAndWorks := by
  intro d slot
  have nz : d.entries ≠ 0 ↔ d.entries.toNat > 0 := by
    rw [ne_eq, ← UInt32.toNat_inj]
    change d.entries.toNat ≠ 0 ↔ _
    omega
  simp [sealHandler, MaySeal, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    UInt64.le_iff_toNat_le, nz, and_assoc]
  grind

theorem seal_effect : SealEffect := by
  intro d slot
  exact ⟨rfl, rfl⟩

private theorem count_fits (a b cap : UInt32) :
    a.toUInt64 + b.toUInt64 ≤ cap.toUInt64 ↔ a.toNat + b.toNat ≤ cap.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
  simp only [UInt32.toNat_toUInt64]
  omega

private theorem amount_fits (a b cap : UInt64) (empty : Prop) :
    (a ≤ a + b ∧ (empty ∨ a + b ≤ cap)) ↔
    (a.toNat + b.toNat < 2^64 ∧ (empty ∨ a.toNat + b.toNat ≤ cap.toNat)) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add]
  by_cases h : empty <;> simp [h] <;> omega

theorem append_iff : AppendOnlyIfAndWorks := by
  intro b d slot
  simp [appendHandler, MayAppend, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    Scalar.eval_ok_pure, count_fits, amount_fits, and_assoc]

theorem append_effect : AppendEffect := by
  intro b d slot next ran
  have allowed := (append_iff b d slot).mp ⟨next, ran⟩
  have fits := allowed.2.2.2.2.2.1
  simp only [appendHandler, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure] at ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ran
  have h1 := d.entries.toNat_lt
  have h2 := b.count.toNat_lt
  simp only [UInt64.toNat_add, UInt32.toNat_toUInt64]
  constructor <;> apply Nat.mod_eq_of_lt <;> omega

theorem allocation_promises : AllocationPromises :=
  ⟨seal_iff, seal_effect, append_iff, append_effect⟩

private theorem noWinner {l : Nat} (x : Inputs (Fin count))
    (h : (pubkeyFieldNonZero (l := l) cfg 120).eval x = .ok false) :
    byteArrayReadPubkey (x.acct cfg).data 120 = Pubkey.zero := by
  apply Classical.byContradiction
  intro nz
  have good := (requirePubkeyFieldNonZero_eval_ok_iff (l := l) cfg 120 0 x).mpr nz
  simp [requirePubkeyFieldNonZero, Query.check, Query.query_bind, h] at good

theorem seal_signed (x : Inputs (Fin count)) (d : Candidate) (slot : UInt64)
    (read : (sealHandler slot).read.eval x = .ok d)
    (ran : ((sealHandler slot).compute d slot).eval = .ok ()) :
    SignedFor x (byteArrayReadPubkey (x.acct cfg).data 72) := by
  have gate := (seal_iff d slot).mp ran
  dsl_unpack sealHandler at read
  simp at read
  obtain ⟨_, _, ⟨empty, rfl⟩ | ⟨_, rfl⟩⟩ := read
  · simp [MaySeal] at gate
    exact ⟨gate.1.1, gate.1.2, gate.2.1, noWinner x empty⟩
  · simp [MaySeal] at gate

theorem append_signed (x : Inputs (Fin count)) (b : Batch) (d : Book) (slot : UInt64)
    (read : (appendHandler b).read.eval x = .ok d)
    (ran : ∃ next, ((appendHandler b).compute d slot).eval = .ok next) :
    SignedFor x (byteArrayReadPubkey (x.acct proposal).data 48) := by
  have gate := (append_iff b d slot).mp ran
  dsl_unpack appendHandler at read
  simp at read
  obtain ⟨_, ⟨empty, rfl⟩ | ⟨_, rfl⟩⟩ := read
  · simp [MayAppend] at gate
    exact ⟨gate.1.1, gate.1.2, gate.2.1, noWinner x empty⟩
  · simp [MayAppend] at gate
end DecisionGov.Distribution.Proofs
