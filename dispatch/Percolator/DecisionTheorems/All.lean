import Percolator.DecisionTheorems.Actions
import Percolator.DecisionTheorems.Examples
import Percolator.DecisionTheorems.Entry
import Percolator.DecisionTrace

namespace DecisionGov.Promises

theorem decisions_keep_promises : DecisionPromises :=
  ⟨whoCan, effect, counts, action_examples whoCan⟩

end DecisionGov.Promises

open Lean in
run_cmd do
  for thm in #[``DecisionGov.Promises.decisions_keep_promises,
      ``DecisionGov.Promises.requiresAuthentication,
      ``DecisionGov.History.adapterGovernanceKeeps] do
    for ax in (← Lean.collectAxioms thm) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
    IO.println s!"Checked {thm} with standard axioms only"
