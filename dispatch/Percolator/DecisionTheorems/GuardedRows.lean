import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TypedIx
import LeanSVM.Verify.SvmPeel

/-! A read-only prelude has used stack space. The transaction bytes are still
    the caller's. Keep that real stack through row selection, parsing and the
    clock syscall, then use lean-svm's general Handler.ran_parsed theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler

def GuardedRow (entry : Ptr → SolanaM Unit) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (c' : Chain) (calls : List CpiCall) : Prop :=
  ∃ st post : SvmState,
    ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) ∧
    MemStackOr (serializeTx c ms sg ix pid) st (fun _ => False) ∧
    MathSpecs.StackRoom st 41 ∧ st.stackSp.toNat % 8 = 0 ∧ st.slot = c.slot ∧ st.cpiCalls = [] ∧
    entry ACC_MEM_LO st = .ok () post ∧ c' = commitIx c ms sg post ∧ post.cpiCalls = calls

namespace GuardedRow
variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {calls : List CpiCall} {entry : Ptr → SolanaM Unit}

theorem of_fresh (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling entry c ms sg ix pid c' calls) : GuardedRow entry c ms sg ix pid c' calls := by
  obtain ⟨s, post, mem, sp, now, _, none, _, _, _, _, _, _, run, result, trace⟩ := ran
  exact ⟨s, post, validSerializedInput_of_mem_eq mem (serializeTx_valid_input_of_bounds c ms sg ix pid bounds),
    MemStackOr.of_mem_eq mem, by unfold MathSpecs.StackRoom; rw [sp]; decide,
    by rw [sp]; decide, now, none, run, result, trace⟩

theorem row {rows : CheckedDispatch.OpcodeRows} {bad : UInt64}
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : GuardedRow (CheckedDispatch.dispatchRows rows bad) c ms sg ix pid c' calls)
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    0 < ix.size ∧ ∃ f, (byteArrayRead ix 0, f) ∈ rows ∧ GuardedRow f c ms sg ix pid c' calls := by
  obtain ⟨st, post, valid, frame, room, align, now, none, run, result, trace⟩ := ran
  obtain ⟨long, chosen⟩ := DispatchFrameTactic.dispatch_opcode_peel
    (body := fun _ _ _ _ op => CheckedDispatch.selectOp rows bad op ACC_MEM_LO) valid run
  have nonempty : 0 < ix.size := by
    refine Nat.pos_of_ne_zero fun empty => ?_
    rw [empty] at long
    exact absurd long (by decide)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) = byteArrayRead ix 0 := by
    have h := serializeTx_ix_byte c ms sg ix pid bounds.2.2 nonempty
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at h
    have above := (canonical bounds pid).ixSpanValid.aboveStack
    exact (frame _ (fun low => low.elim (Nat.not_lt.mpr above) id)).trans h
  rw [byte] at chosen
  obtain ⟨f, member, body⟩ := (CheckedDispatch.selectOp_iff unique).mp chosen
  exact ⟨nonempty, f, member, st, post, valid, frame, room, align, now, none, body, result, trace⟩

theorem inner {n : Nat} {bad : UInt64}
    (ran : GuardedRow (CheckedDispatch.exactly n entry bad) c ms sg ix pid c' calls) :
    GuardedRow entry c ms sg ix pid c' calls := by
  obtain ⟨s, post, valid, frame, room, align, now, none, run, result, trace⟩ := ran
  unfold CheckedDispatch.exactly Input.numAccounts at run
  have r := SvmPeel.bind_rawLoadU64_ok run
  exact ⟨s, post, valid, frame, room, align, now, none,
    (SvmPeel.bind_require_ok (SvmPeel.bind_require_ok r).2).2, result, trace⟩

/-- A success must have parsed a full, distinct account prefix. -/
private theorem parsed {n : Nat} {bad : UInt64} {st post : SvmState}
    {rest : Query.Cursor (Fin n) → SolanaM Unit}
    (bounds : AgaveTxBounds c ms sg ix)
    (valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size))
    (fits : n < 2 ^ 64)
    (run : withPrefixTrailing n ACC_MEM_LO bad rest st = .ok () post) :
    ∃ _ : n ≤ ms.length, StrictInput.Prefix n c ms sg ix pid := by
  have count : n ≤ ms.length := by
    have ge := (SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok run)).1
    have le := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ge)
    rw [valid.numAccsEq, txAccSpecs_length, UInt64.toNat_ofNat_of_lt' fits,
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt bounds.1 (by decide))] at le
    exact le
  refine ⟨count, bounds, ?_⟩
  refine Classical.byContradiction fun alias => ?_
  have le : n ≤ (txAccSpecs c ms sg).length := by rwa [txAccSpecs_length]
  obtain ⟨num, req, first⟩ := parsePrefix_head n valid le
  unfold withPrefixTrailing at run
  rw [CheckedDispatch.bind_ok num, req, pure_bind, first, DslGenericEntry.parseSlotsFlat_eq_parseSlotsStrict,
    StrictInput.bind_error (parseSlotsStrict_reject_alias n bad valid alias count)] at run
  cases run

/-- Long-lived effects are the writes of the actual handler even after
    the address checks have left temporary data on the stack. -/
theorem no_call {n : Nat} {len : UInt64} {α : Type} (h : UInt64 → Handler 1 (Fin n) len α Unit)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ())
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : GuardedRow (Handler.entry h getClockSlot Err.invalidAccountData) c ms sg ix pid c' calls)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ (x : Query.Inputs (Fin n)) (v : α), Saw x c ms sg ix pid ∧
      (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧ (h c.slot).read.eval x = .ok v ∧
      ((h c.slot).compute v c.slot).eval = .ok () ∧
      (∀ i, (x.acct i).data.size < 2^64) ∧ calls = [] ∧
      Wrote c c' pid [(x.key ((h c.slot).targets 0), ((h c.slot).fields 0 v c.slot ()).words)] := by
  obtain ⟨s, post, valid, frame, room, align, now, none, run, rfl, rfl⟩ := ran
  obtain ⟨count, distinct⟩ := parsed (pid := pid) bounds valid fits run
  let b := distinct.slots
  have full : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true := fun j => distinct.full _ j.isLt
  have input : ValidSerializedInput s ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := valid
  obtain ⟨_, w, clock, rfl, _⟩ := fwd_getClockSlot s room align
  have shape := getClockSlot_frame clock.run
  have route : Handler.entry h getClockSlot Err.invalidAccountData ACC_MEM_LO s =
      (h s.slot).run (pure s.slot) (trailingCursor b (prefixIndex n count) n) w := by
    unfold Handler.entry
    rw [withPrefixTrailing_run n Err.invalidAccountData _ b input count full]
    exact CheckedDispatch.bind_ok clock.run
  rw [route, now] at run
  have mem : MemStackOr b.sPre w (fun _ => False) := frame.trans_same clock.mem
  obtain ⟨v, u, before, done, _, saw, sat, read, computed, _, _, _, only, _, wrote,
    stepped, agree, made, _, _⟩ := Handler.ran_parsed (h c.slot) safe bound b count full mem run
  cases u
  rw [quiet] at stepped
  cases stepped
  refine ⟨_, v, saw, sat, read, computed, fun i => ?_, ?_, ?_⟩
  · exact TxCommitFrame.slot_size_lt (canonical bounds pid) (prefixIndex n count i)
  · rw [made, only, shape]; exact none
  · simp only [List.ofFn_succ, List.ofFn_zero] at wrote
    refine ⟨wrote.owned, fun p listed a get => (agree _).trans (wrote.written p listed a get),
      fun q a get out => (agree _).trans (wrote.kept q a get out), fun q out => ?_, rfl, rfl⟩
    refine Eq.trans ?_ (wrote.others q out)
    unfold Chain.acctOrEmpty
    rw [agree q]

end GuardedRow
end DecisionGov.History
