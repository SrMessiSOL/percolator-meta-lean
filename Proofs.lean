import DecisionGov.Policy
import DecisionGov.Bootstrap
import DecisionGov.Schedule
import DecisionGov.Genesis
import DecisionGov.TopUp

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
