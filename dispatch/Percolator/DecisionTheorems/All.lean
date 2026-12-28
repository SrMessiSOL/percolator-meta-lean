import Percolator.DecisionTheorems.Actions
import Percolator.DecisionTheorems.Examples
import Percolator.DecisionTheorems.Entry
import Percolator.DecisionTheorems.Authentication
import Percolator.DecisionTheorems.Receipt
import Percolator.DecisionTheorems.Reservation
import Percolator.DecisionTrace
import Percolator.DecisionTheorems.DispatchHistory

namespace DecisionGov.Promises

theorem decisions_keep_promises : DecisionPromises :=
  ⟨whoCan, effect, counts, action_examples whoCan⟩

theorem authentication_uses_receipt : AuthenticationAddress :=
  authenticationAddress receiptBound

theorem reservation_keeps_promises : Reservation :=
  reservationEffect receiptBound

end DecisionGov.Promises

open Lean in
run_cmd do
  for thm in #[``DecisionGov.Promises.decisions_keep_promises,
      ``DecisionGov.Promises.requiresAuthentication,
      ``DecisionGov.Promises.authenticationFrame,
      ``DecisionGov.Promises.authentication_uses_receipt,
      ``DecisionGov.Promises.canonicalCheck,
      ``DecisionGov.Promises.receiptBound,
      ``DecisionGov.Promises.reservation_keeps_promises,
      ``DecisionGov.History.adapterGovernanceKeeps,
      ``DecisionGov.History.after_step,
      ``DecisionGov.History.dispatchGovernanceKeeps] do
    for ax in (← Lean.collectAxioms thm) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
    IO.println s!"Checked {thm} with standard axioms only"
