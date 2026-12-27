import DecisionGov.Distribution.Proofs.Create
import DecisionGov.Distribution.Proofs.Allocation
import DecisionGov.Distribution.Proofs.Payout
import DecisionGov.Distribution.Proofs.Genesis
import DecisionGov.Distribution.Proofs.Retention

/-! Reject dependencies on sorryAx or custom axioms in the Distribution guarantees. -/
open Lean DecisionGov.Distribution DecisionGov.Distribution.Proofs in
run_cmd do
  for thm in #[``init_safe, ``init_bounded, ``writeConfig_safe, ``writeConfig_bounded,
      ``create_safe, ``create_bounded, ``writeProposal_safe, ``writeProposal_bounded,
      ``init_whoCan, ``create_whoCan, ``init_effect, ``create_effect, ``finalRent_exact,
      ``seal_safe, ``seal_bounded, ``append_safe, ``append_bounded, ``allocation_promises,
      ``seal_signed, ``append_signed,
      ``register_fullAllocation, ``trigger_matchesVote, ``register_recordsVote, ``trigger_fullAllocation,
      ``castBallot_retainsSnapshot, ``retireLive_retainsSnapshot,
      ``payout_saturates, ``claim_iff, ``burn_iff, ``consumed_entry_rejected, ``payout_entry_offset,
      ``claim_authorized, ``burn_authorized, ``claim_effect, ``claim_consumption, ``claim_emit,
      ``burn_safe, ``burn_bounded, ``claim_safe, ``claim_bounded] do
    for ax in (← Lean.collectAxioms thm) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
