import Percolator.DecisionReads
import Percolator.DecisionProofs
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.PromiseHandler

/-! Successful runs of the adapter's opcode table, at the lean-svm handler boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.GovernanceModule
open Percolator.GovernanceModule.Decision

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {gov : Pubkey} {calls : List CpiCall} {address : Address}

/-- Only the canonical address check for a new publication is needed here.
    A veto reads and modifies an existing receipt in place. -/
def AddressChecked (address : Address) (gov : Pubkey) (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop :=
  byteArrayRead ix 0 ≠ VETO → ∀ x, Saw x c ms sg ix gov → MarketKey address c x

private theorem receiptWrite {x : Query.Inputs (Fin count)} {w : Writes}
    (small : (x.acct receipt).data.size < 2 ^ 64) (saw : Saw x c ms sg ix gov)
    (sat : receiptSpec.Sat x receipt) (wrote : Wrote c c' gov [(x.key receipt, w.words)]) :
    WriteAt gov (x.key receipt) c c' w := by
  obtain ⟨a, get, seen, own, live⟩ := saw.account sat rfl
  have here := TxCommitAuto.acctOrEmpty_eq get
  have exactLen : UInt64.ofNat (x.acct receipt).data.size = 144 := sat.exactSize _ rfl
  have size : a.data.size = 144 := by
    rw [← seen, ← UInt64.toNat_ofNat_of_lt' small, exactLen]
    rfl
  have post : c'.acctOrEmpty (x.key receipt) =
      { a with data := DslLifecycle.applyWordsBytes a.data w.words } := by
    rw [← TypedRecord.afterWrites_eq]
    exact TxCommitAuto.acctOrEmpty_eq (wrote.written _ (List.Mem.head _) a get)
  constructor
  · rwa [here]
  · rw [post]; exact live
  · rw [post]; exact own
  · simp [post, size]
  · rw [post, here]
  · intro k ne
    have kept := wrote.others k (by simpa using ne)
    unfold project IsGovProposal IsRecord govProposalAt
    simp only [kept]

/-- All three handlers have a single receipt target and no CPI. Share the
    entire execution proof, including account selection and the write frame. -/
private theorem executed {α : Type} {len : UInt64} (h : UInt64 → Handler 1 (Fin count) len α Unit)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ())
    (size : UInt64) (specs : (h c.slot).specs = decisionSpecs size)
    (target : (h c.slot).targets 0 = receipt)
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (Handler.entry h getClockSlot Err.invalidAccountData) c ms sg ix gov c' calls) :
    ∃ (x : Query.Inputs (Fin count)) (v : α), Saw x c ms sg ix gov ∧
      (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧ (h c.slot).read.eval x = .ok v ∧
      ((h c.slot).compute v c.slot).eval = .ok () ∧
      WriteAt gov (x.key receipt) c c' ((h c.slot).fields 0 v c.slot ()) ∧ calls = [] := by
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, rfl, rfl⟩ := ran
  obtain ⟨enough, v, new, _, saw, sat, read, computed, silent, wrote⟩ :=
    Handler.ran_no_call h safe bound quiet bounds same stack now none run
  cases new
  refine ⟨_, v, saw, sat, read, computed, receiptWrite ?_ saw ?_ ?_, silent⟩
  · exact TxCommitFrame.slot_size_lt (HandlerContract.canonical bounds gov)
      (VerifiedHandler.prefixIndex count enough receipt)
  · rw [specs] at sat
    exact receiptSat sat
  · simpa only [List.ofFn_succ, List.ofFn_zero, target] using wrote

set_option maxRecDepth 8192

theorem handleParameter_eq : handleParameter =
    CheckedDispatch.exactly count (Handler.entry parameterHandler getClockSlot Err.invalidAccountData)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _

theorem handleAdd_eq : handleAdd =
    CheckedDispatch.exactly count (Handler.entry addTargetHandler getClockSlot Err.invalidAccountData)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _

theorem handleRevoke_eq : handleRevoke =
    CheckedDispatch.exactly count (Handler.entry revokeHandler getClockSlot Err.invalidAccountData)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _

set_option maxRecDepth 4096 in
theorem handlerStep (bounds : AgaveTxBounds c ms sg ix) (key : AddressChecked address gov c ms sg ix)
    (ran : RanCalling (CheckedDispatch.dispatchRows rows Err.invalidInstructionData) c ms sg ix gov c' calls) :
    Step address (project gov c) (project gov c') ∧ calls = [] := by
  have parameter (op : byteArrayRead ix 0 ≠ VETO)
      (run : RanCalling handleParameter c ms sg ix gov c' calls) :
      Step address (project gov c) (project gov c') ∧ calls = [] := by
    rw [handleParameter_eq] at run
    obtain ⟨_, run⟩ := RanCalling.exactly bounds run
    obtain ⟨x, d, saw, _, read, ok, f, silent⟩ := executed parameterHandler
      (parameterHandler_safe _) (parameterHandler_bounded _) (fun _ _ _ => rfl) 391 rfl rfl bounds run
    exact ⟨parameterStep d _ (parameterInput saw read (key op x saw)) ok f, silent⟩
  obtain ⟨_, handler, member, ran⟩ := RanCalling.row bounds ran
  simp only [rows, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at member
  rcases member with ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨_, rfl⟩
  · rw [handleAdd_eq] at ran
    obtain ⟨_, ran⟩ := RanCalling.exactly bounds ran
    obtain ⟨x, t, saw, _, read, ok, f, silent⟩ := executed addTargetHandler
      (addTargetHandler_safe _) (addTargetHandler_bounded _) (fun _ _ _ => rfl) 424 rfl rfl bounds ran
    exact ⟨targetStep t _ (targetInput saw read (key (by rw [op]; decide) x saw)) ok f, silent⟩
  · exact parameter (by rw [op]; decide) ran
  · exact parameter (by rw [op]; decide) ran
  · rw [handleRevoke_eq] at ran
    obtain ⟨_, ran⟩ := RanCalling.exactly bounds ran
    obtain ⟨_, v, saw, sat, read, ok, f, silent⟩ := executed revokeHandler
      (revokeHandler_safe _) (revokeHandler_bounded _) (fun _ _ _ => rfl) 391 rfl rfl bounds ran
    exact ⟨vetoStep address v _ (vetoInput saw sat read f.size) ok f, silent⟩

end DecisionGov.History
