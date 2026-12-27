# MetaDAO proposal history

The [dispatch adapter](dispatch/Percolator/GovernanceModule.lean) now binds every published receipt to one address in its DAO. The previous adapter accepted a blank account named in the signed Squads message. It rejected writing that account twice, but by itself did not prevent the same proposal number from naming a different account. The historical entrypoint build remains a regression reference only.

## What Lean proves

The [consumer contract](https://github.com/aeyakovenko/percolator-lean/blob/26b0e06d26e6dd5a732229a7dab22d486603645c/Percolator/Incentives/Proofs/TargetOnce.lean#L22-L50) is `Percolator.Incentives.GovernanceKeeps`. [The adapter theorem](dispatch/Percolator/DecisionTrace.lean) establishes it for any two ordered points in a finite trace of decoded handler updates, starting with no live proposal under the program ID. Both properties hold across arbitrary numbers of intervening decisions.

| Consumer rule | Result |
|---|---|
| OneProposalPerNumber | Within one DAO, two records with the same proposal number must be the same account. The payload remains unchanged. Different DAOs may reuse numbers. |
| WhatPassedStays | A published receipt stays at its original address. A later veto may change its status from 1 to 2. A vetoed receipt stays vetoed and retains every other field. |

The [history induction](dispatch/Percolator/DecisionHistory.lean) quantifies over any fixed address function. It neither assumes unique external proposal numbers nor requires an injective address function. The [handler proofs](dispatch/Percolator/DecisionWrites.lean) match the actual DSL write lists to the typed consumer record. The [account proofs](dispatch/Percolator/DecisionEffects.lean) apply the pinned reader to the resulting bytes and derive a history step. The [bridge](dispatch/Percolator/DecisionBridge.lean) uses the consumer's own live-record predicate and decoder.

The [build](scripts/incentives.cjs) verifies the pinned source and the extracted contract with SHA-256. It imports the definition block verbatim with its record dependencies, separately from the original governance implementation that shares the replacement's module name. The final theorem rejects dependencies outside the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Run the [dispatch commands](RUNTIME.md#dispatch-compatibility) to reproduce it.

## Runtime boundary

The trace assumes correct account selection, decoded fields, the result of the address check, and a committed receipt write that retains its owner, length and positive balance. Unrelated records must be unchanged. Reservation starts from an empty System account and leaves a blank header. Failed transactions and unrelated calls must leave the proposal view unchanged. These are premises of the proof. The raw PDA checks, transaction decoding, System CPI, compiler, validator and external governance programs are outside the theorem. The proof does not guarantee that every valid proposal can be executed.

Use a fresh program ID or separately establish that its existing records satisfy the initial invariant. No migration of old receipts is provided.

## Client sequence

1. Derive the receipt PDA under the adapter using the seeds `[b"gvrp", dao, proposal_number_le_u64]`. The number is the MetaDAO proposal number, in the range 1 through 4,294,967,295. The Squads transaction index is separate.
2. Commit this address in the Squads transaction. If the assigned number changes before initialization, the action must be rebuilt for the actual number. The adapter refuses the stale address.
3. Before execution, anyone can sponsor the blank PDA using [opcode 4](README.md#wire-format). If another sponsor already reserved it, check the owner, size, balance and blank header and reuse it. The System call covers only the missing rent. There is no close or refund instruction for reserved receipts.
4. Execute the passed action. A later veto names the original number and receipt. Its own ballot number must be higher. Applying or cancelling the change in Incentives is a separate call.

The [signed replay](results/governance-scope.txt) commits a second address throughout a fresh copy of a passed decision and checks rollback. It also exercises two DAOs with proposal 7. The [direct tests](results/decision-dsl.txt) include 308 comparisons on common inputs and 36 dispatch-only cases. The [market tests](results/governance-dispatch.txt) cover all three actions and their vetoes in isolated local banks.

## TWAP is separate

[Compatibility tests](results/twap-authorities.txt) run the Rust and Lean TWAP initializers. Both reject the multisig created by the pinned Futarchy fixture. Both accept a simulated one-member version with all permissions and a seven-day delay. Two independent test authorities then exercise signed custody with Lean-created configurations. The [policy tests](results/twap-policy.txt) use a one-member Squads fixture to configure savings, buybacks and the COIN destination. They do not exercise another DAO's voting system. No funds or votes reached a public network.
