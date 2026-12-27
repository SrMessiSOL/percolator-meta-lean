import DecisionGov.Policy
import DecisionGov.Bootstrap
import DecisionGov.Schedule
import DecisionGov.Genesis
import DecisionGov.TopUp
import DecisionGov.Election
import DecisionGov.Strategy
import DecisionGov.Insurance
import DecisionGov.Receipt
import DecisionGov.NoWinner

#print axioms DecisionGov.authorized_fields
#print axioms DecisionGov.rejected_cannot_publish
#print axioms DecisionGov.cannot_publish_twice
#print axioms DecisionGov.no_late_publication
#print axioms DecisionGov.Schedule.acceptedSchedule
#print axioms DecisionGov.Schedule.expired
#print axioms DecisionGov.Bootstrap.ready_has_both_sides
#print axioms DecisionGov.Bootstrap.conserved
#print axioms DecisionGov.Genesis.ignores_protected
#print axioms DecisionGov.Genesis.bounded
#print axioms DecisionGov.Genesis.missing_evidence_blocks
#print axioms DecisionGov.Genesis.planned_reserves
#print axioms DecisionGov.Genesis.observed_ready
#print axioms DecisionGov.TopUp.needs_extra_unit
#print axioms DecisionGov.TopUp.floor_alone_rejected
#print axioms DecisionGov.TopUp.shares_protected
#print axioms DecisionGov.Distribution.seal_conserved
#print axioms DecisionGov.Distribution.claim_conserved
#print axioms DecisionGov.Distribution.claimTo_conserved
#print axioms DecisionGov.Distribution.expire_conserved
#print axioms DecisionGov.Distribution.claim_authorized
#print axioms DecisionGov.Distribution.claim_effect
#print axioms DecisionGov.Distribution.no_double_claim
#print axioms DecisionGov.Distribution.expired_balance
#print axioms DecisionGov.Distribution.history_conserved
#print axioms DecisionGov.Distribution.history_immutable
#print axioms DecisionGov.Distribution.history_preserves_zero
#print axioms DecisionGov.Distribution.no_double_claim_after
#print axioms DecisionGov.Election.tally_bound
#print axioms DecisionGov.Election.trigger_requires
#print axioms DecisionGov.Election.trigger_conserves
#print axioms DecisionGov.Election.no_reseal
#print axioms DecisionGov.Election.unique_majority
#print axioms DecisionGov.Election.closed_accounting
#print axioms DecisionGov.Strategy.registration_preserves
#print axioms DecisionGov.Strategy.trigger_is_winner
#print axioms DecisionGov.Strategy.credit_sources
#print axioms DecisionGov.Strategy.fund_terms
#print axioms DecisionGov.Strategy.fund_conserves
#print axioms DecisionGov.Strategy.preflight_thresholds
#print axioms DecisionGov.Strategy.step_preserves
#print axioms DecisionGov.Strategy.history_preserves
#print axioms DecisionGov.Strategy.no_receipt_replay
#print axioms DecisionGov.Strategy.no_second_position
#print axioms DecisionGov.Insurance.virtual_positive
#print axioms DecisionGov.Insurance.redeem_bound
#print axioms DecisionGov.Insurance.payout_bound
#print axioms DecisionGov.Insurance.principal_cap
#print axioms DecisionGov.Insurance.extinct_position
#print axioms DecisionGov.Insurance.burn_rate_safe
#print axioms DecisionGov.Insurance.deposit_conserved
#print axioms DecisionGov.Insurance.deposit_rounding
#print axioms DecisionGov.Insurance.retire_bounds
#print axioms DecisionGov.Insurance.retire_conserved
#print axioms DecisionGov.Insurance.no_second_retirement
#print axioms DecisionGov.Receipt.part_le_cash
#print axioms DecisionGov.Receipt.payout_bounds
#print axioms DecisionGov.Receipt.withdraw_conserves
#print axioms DecisionGov.Receipt.forfeit_zero
#print axioms DecisionGov.NoWinner.trigger_closed
#print axioms DecisionGov.NoWinner.no_claim_or_burn
#print axioms DecisionGov.NoWinner.step_preserves
#print axioms DecisionGov.NoWinner.history_preserves
#print axioms DecisionGov.NoWinner.no_late_winner
#print axioms DecisionGov.NoWinner.withdraw_after_retract
