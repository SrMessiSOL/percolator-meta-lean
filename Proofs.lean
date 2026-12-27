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
import DecisionGov.Accounting
import DecisionGov.Subledger
import DecisionGov.InsurancePar
import DecisionGov.MetaWire
import DecisionGov.Controller
import DecisionGov.Setup
import DecisionGov.Rewards
import DecisionGov.Twap
import DecisionGov.V16
import DecisionGov.BidBook
import DecisionGov.Auction
import DecisionGov.LegacyVote
import DecisionGov.LegacyBallot
import DecisionGov.PoolMath
import DecisionGov.AccountWire
import DecisionGov.LegacyDistribution
import DecisionGov.SubledgerWire
import DecisionGov.PoolFlow
import DecisionGov.ControllerWire
import DecisionGov.RewardWire
import DecisionGov.TwapWire
import DecisionGov.BookWire
import DecisionGov.BookExecution
import DecisionGov.PoolExit
import DecisionGov.TwapCustody
import DecisionGov.SubledgerProgram
import DecisionGov.TwapProgram
import DecisionGov.MarketProgram

#print axioms DecisionGov.BookWire.slot_in_book
#print axioms DecisionGov.BookExecution.carried_share_le
#print axioms DecisionGov.BookExecution.carry_conservation
#print axioms DecisionGov.TwapCustody.rehandoff_preserves_buffer
#print axioms DecisionGov.ControllerWire.shortfall_rejected
#print axioms DecisionGov.publication_fields
#print axioms DecisionGov.veto_fields
#print axioms DecisionGov.Accounting.balanced_split
#print axioms DecisionGov.Accounting.plan_conserved
#print axioms DecisionGov.Auction.wide_product_exact
#print axioms DecisionGov.Auction.mul_div_checked
#print axioms DecisionGov.Twap.ReusableTwapProgram.rotation_preserves_state
#print axioms DecisionGov.Twap.eviction_conserves
#print axioms DecisionGov.Controller.unlisted_rejected
#print axioms DecisionGov.Controller.unsigned_rejected
#print axioms DecisionGov.Controller.published_deadline_bound
#print axioms DecisionGov.Controller.trade_fee_capped
#print axioms DecisionGov.Controller.activation_binds_insurance
#print axioms DecisionGov.LegacyBallot.failed_cpi_rolls_back
#print axioms DecisionGov.LegacyBallot.tied_support_rejected
#print axioms DecisionGov.LegacyBallot.half_turnout_rejected
#print axioms DecisionGov.PoolMath.burn_le_retired
#print axioms DecisionGov.LegacyVote.no_early_fallback
#print axioms DecisionGov.LegacyVote.legacy_winner_restores_execution
#print axioms DecisionGov.MetaWire.packed
#print axioms DecisionGov.Rewards.no_overallocation
#print axioms DecisionGov.Rewards.payment_conserved
#print axioms DecisionGov.Setup.raw_supply_exact
#print axioms DecisionGov.Setup.default_raw_units
#print axioms DecisionGov.Setup.TWAP.init_requires_membership
#print axioms DecisionGov.Setup.TWAP.init_requires_week
#print axioms DecisionGov.Subledger.generation_roundtrip
#print axioms DecisionGov.Subledger.delta_conservation
#print axioms DecisionGov.Twap.Market0Surplus.budget_le_surplus
#print axioms DecisionGov.Twap.Market0Insurance.handoff_protected
#print axioms DecisionGov.Twap.Market0Insurance.profit_floor_monotone
#print axioms DecisionGov.Twap.Market0Insurance.pull_protected
#print axioms DecisionGov.Twap.State.execution_protected
#print axioms DecisionGov.V16.init_size
#print axioms DecisionGov.V16.fee_capture_count
#print axioms DecisionGov.V16.rotate_signatures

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
#print axioms DecisionGov.InsurancePar.deposit_balanced
#print axioms DecisionGov.InsurancePar.deposit_delta
#print axioms DecisionGov.InsurancePar.deposit_inventory
#print axioms DecisionGov.InsurancePar.withdraw_net
#print axioms DecisionGov.InsurancePar.withdraw_balanced
#print axioms DecisionGov.InsurancePar.withdraw_delta
#print axioms DecisionGov.InsurancePar.withdraw_inventory
#print axioms DecisionGov.InsurancePar.withdrawal_settles
#print axioms DecisionGov.InsurancePar.virtual_ratio
#print axioms DecisionGov.InsurancePar.mint_at_par
#print axioms DecisionGov.InsurancePar.redeem_at_par
#print axioms DecisionGov.InsurancePar.shares_conserved
#print axioms DecisionGov.InsurancePar.share_limbs
