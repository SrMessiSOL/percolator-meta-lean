import DecisionGov.GenesisRetire
import DecisionGov.GenesisBallotProofs
import LeanSVM.Verify.DslAuto

/-! The Handler update model covers the account reads, scalar transition
    and field writes. The PDA checks and Distribution invocation are tested
    separately in the signed differential replay. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

theorem trigger_safe (now : UInt64) : (triggerHandler now).toUpdateN.Safe := by
  dsl_safe triggerHandler now

theorem trigger_bounded (now : UInt64) : (triggerHandler now).toUpdateN.Bounded := by
  dsl_bounded triggerHandler now

theorem inactive_safe (now : UInt64) : (retireInactive now).toUpdateN.Safe := by
  dsl_safe retireInactive now

theorem inactive_bounded (now : UInt64) : (retireInactive now).toUpdateN.Bounded := by
  dsl_bounded retireInactive now

theorem live_safe (now : UInt64) : (retireLive now).toUpdateN.Safe := by
  dsl_safe retireLive now

theorem live_bounded (now : UInt64) : (retireLive now).toUpdateN.Bounded := by
  dsl_bounded retireLive now

/-- Strict majorities over the whole UInt64 range, with Rust's widening
    modelled by computing the doubled principal in the naturals. -/
theorem strict_majority (v n : UInt64) : v > n >>> 1 ↔ 2 * v.toNat > n.toNat := by
  change (n >>> 1) < v ↔ _
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem seal_iff (d : TriggerData) (slot : UInt64) :
    (canSeal d slot).eval = .ok () ↔
      (d.schedule.endSlot ≤ slot ∧ slot < d.schedule.refundSlot) ∧
      2 * d.voted.toNat > d.live.toNat ∧ 2 * d.support.toNat > d.voted.toNat := by
  simp [canSeal, Scalar.eval_ok_bind, Scalar.eval_ok_require, ← strict_majority]

theorem refund_gate (d : TerminalData) (sealed : Bool) (slot flags : UInt64)
    (ok : (terminalFlags d sealed slot).eval = .ok flags) :
    d.schedule.endSlot ≤ slot ∧ (sealed = true ∨ d.executed = true ∨ d.schedule.refundSlot ≤ slot) := by
  simp only [terminalFlags, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨_, start, _, gate, _⟩ := ok
  exact ⟨start, or_assoc.mp gate⟩

theorem retired_principal (d : Retirement) (slot : UInt64) (r : Retired)
    (ok : (retireTallies d slot).eval = .ok r) :
    r.support.principal.toNat + d.previous.principal.toNat = d.support.principal.toNat ∧
    r.globalVotes.principal.toNat + d.previous.principal.toNat = d.globalVotes.principal.toNat := by
  simp only [retireTallies, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at ok
  obtain ⟨_, _, support, hs, total, ht, rfl⟩ := ok
  exact ⟨by simpa using (retally_conserves _ _ support 0 hs).1,
    by simpa using (retally_conserves _ _ total 0 ht).1⟩

end DecisionGov.GenesisVote

open Lean in
run_cmd do
  for thm in #[``DecisionGov.GenesisVote.seal_iff, ``DecisionGov.GenesisVote.refund_gate,
      ``DecisionGov.GenesisVote.retally_conserves, ``DecisionGov.GenesisVote.retired_principal] do
    for ax in (← Lean.collectAxioms thm) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
