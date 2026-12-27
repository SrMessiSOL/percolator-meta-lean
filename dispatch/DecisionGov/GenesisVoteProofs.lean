import DecisionGov.GenesisVote
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionHandler

/-! What a successful Genesis Vote attestation establishes in the Handler model.
    The variable-length PDA seeds are checked by the outer authenticate guard. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify Roles

theorem executed_safe (now : UInt64) : (assertExecuted now).toUpdateN.Safe := by
  dsl_safe assertExecuted now

theorem executed_bounded (now : UInt64) : (assertExecuted now).toUpdateN.Bounded := by
  dsl_bounded assertExecuted now

theorem ended_safe (now : UInt64) : (assertBootstrapEnded now).toUpdateN.Safe := by
  dsl_safe assertBootstrapEnded now

theorem ended_bounded (now : UInt64) : (assertBootstrapEnded now).toUpdateN.Bounded := by
  dsl_bounded assertBootstrapEnded now

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

private theorem observe {α : Type} (h : UInt64 → Handler 0 (Fin count) 1 α Unit)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ())
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (Handler.entry h getClockSlot Err.invalidAccountData) c ms sg ix pid c' calls) :
    (∀ k, c'.acctOrEmpty k = c.acctOrEmpty k) ∧ calls = [] ∧
    ∃ (x : Query.Inputs (Fin count)) (v : α), Saw x c ms sg ix pid ∧
      (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok () := by
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, rfl, rfl⟩ := ran
  obtain ⟨_, v, new, _, saw, _, read, computed, silent, wrote⟩ :=
    Handler.ran_no_call h safe bound quiet bounds same stack now none run
  cases new
  exact ⟨fun k => wrote.others k (by simp), silent, _, v, saw, read, computed⟩

/-- A successful query witnesses the proposal's own execution byte or the
    inclusive bootstrap deadline. No handler can write an account or invoke a CPI. -/
theorem attestations (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (CheckedDispatch.dispatchRows rows Err.invalidInstructionData) c ms sg ix pid c' calls) :
    (∀ k, c'.acctOrEmpty k = c.acctOrEmpty k) ∧ calls = [] ∧
    ∃ x : Query.Inputs (Fin count), Saw x c ms sg ix pid ∧
      ((byteArrayRead ix 0 = 5 ∧ byteArrayRead (c.acctOrEmpty (x.key witness)).data 96 = 1) ∨
       (byteArrayRead ix 0 = 6 ∧ byteArrayReadU64 (c.acctOrEmpty (x.key config)).data 233 ≤ c.slot)) := by
  obtain ⟨_, handler, member, run⟩ := RanCalling.row bounds ran
  simp only [rows, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at member
  rcases member with ⟨op, rfl⟩ | ⟨op, rfl⟩
  · rw [show handleExecuted = Handler.entry assertExecuted getClockSlot Err.invalidAccountData by
      funext i; unfold handleExecuted; exact DslEvent.verifiedBody_eq ..] at run
    obtain ⟨kept, silent, x, _, saw, read, _⟩ := observe assertExecuted
      (executed_safe _) (executed_bounded _) (fun _ _ _ => rfl) bounds run
    refine ⟨kept, silent, x, saw, Or.inl ⟨op, ?_⟩⟩
    rw [← saw.acct witness]
    dsl_unpack assertExecuted at read
    grind only
  · rw [show handleEnded = Handler.entry assertBootstrapEnded getClockSlot Err.invalidAccountData by
      funext i; unfold handleEnded; exact DslEvent.verifiedBody_eq ..] at run
    obtain ⟨kept, silent, x, _, saw, read, ok⟩ := observe assertBootstrapEnded
      (ended_safe _) (ended_bounded _) (fun _ _ _ => rfl) bounds run
    refine ⟨kept, silent, x, saw, Or.inr ⟨op, ?_⟩⟩
    rw [← saw.acct config]
    dsl_unpack assertBootstrapEnded at read
    dsl_unpack assertBootstrapEnded at ok
    grind only

#print axioms attestations
end DecisionGov.GenesisVote

open Lean in
run_cmd do
  for ax in (← Lean.collectAxioms ``DecisionGov.GenesisVote.attestations) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in Genesis Vote attestations"
