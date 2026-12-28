import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.AccountHeaderTactic
import LeanSVM.Verify.CpiSlotEffect

/-! A stack-only guard preserves the serialized transaction, including duplicate slots. -/
set_option autoImplicit false
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto

theorem frame_u8 {s t : SvmState} {p : Ptr} (frame : MemStackOr s t (fun _ => False))
    (high : STACK_MEM_HI.toNat ≤ p.toNat) : t.mem p = s.mem p :=
  frame p fun bad => bad.elim (Nat.not_lt.mpr high) id

private theorem frame_word {s t : SvmState} {p : Ptr} (frame : MemStackOr s t (fun _ => False))
    (high : STACK_MEM_HI.toNat ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange fits fun _ at_ => frame_u8 frame (Nat.le_trans high at_.1)

theorem valid_of_stack {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {t : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (frame : MemStackOr (serializeTx c ms sg ix pid) t (fun _ => False)) :
    ValidSerializedInput t ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) := by
  have valid := serializeTx_valid_input_of_bounds c ms sg ix pid bounds
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨valid.aboveAccLo, valid.noWrap, valid.lenLt64,
    (frame_word frame high (by decide)).trans valid.numAccsEq, ?_, ?_⟩
  · intro k hk
    have slot := valid.slotsValid k hk
    unfold ValidAccSlot at slot ⊢
    split at slot
    · rename_i dup
      rw [ite_eq_left dup]
      have above := valid.accPtr_toNat (Nat.le_of_lt hk)
      exact ⟨(frame_u8 frame (by omega)).trans slot.1, slot.2⟩
    · rename_i nd
      rw [ite_eq_right nd]
      have span : SpanValid (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) 88 :=
        (CpiSlotEffect.slot_bounds valid hk (Bool.eq_false_iff.mpr nd)).1.mono (Nat.le_add_right _ _)
      have header := (AccountHeaderTactic.HdrEq.of_memStackOr span frame (fun _ _ => id)).symm
      obtain ⟨marker, signer, writable, executable, key, owner, lamports, len, fit⟩ := slot
      exact ⟨header.1.trans marker, header.2.trans signer, header.3.trans writable,
        header.4.trans executable, header.5.trans key, header.6.trans owner,
        header.7.trans lamports, header.8.trans len, fit⟩
  · have ptr := valid.accPtr_toNat (Nat.le_refl _)
    have fit := valid.noWrap
    have off := accOffsetNat_le_total (Nat.le_refl (txAccSpecs c ms sg).length)
    exact (frame_word frame (p := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg))
      (by unfold afterAccsPtr; omega) (by unfold afterAccsPtr; omega)).trans valid.ixLenEq

end DecisionGov.History
