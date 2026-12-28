# MetaDAO proposal history

The [dispatch adapter](dispatch/Percolator/GovernanceModule.lean) now binds every published receipt to one address in its DAO. The previous adapter accepted a blank account named in the signed Squads message. It rejected writing that account twice, but by itself did not prevent the same proposal number from naming a different account. The historical entrypoint build remains a regression reference only.

## The decision interface

The goal is to replace the test producer of `GovProposal` records for Incentives. MetaDAO runs the decision markets. Squads supplies the execution authority. The four actions of the adapter serve this interface independently of the other Rust programs.

Read the [implementation](dispatch/Percolator/GovernanceModule.lean) alongside [the promises](dispatch/Percolator/DecisionAudit/Actions.lean). The input rules describe the actual [MetaDAO and Squads account bytes](dispatch/Percolator/DecisionAudit/Publish.lean) and the [veto conditions](dispatch/Percolator/DecisionAudit/Veto.lean). The [line count](results/governance-surface.txt) includes shared local implementation files and separates the older history model, upstream dependencies and proof files.

| Action | Conditions in addition to the shared envelope | Effect on the receipt |
| --- | --- | --- |
| AddTarget | An unused receipt, a positive proposal number, a value up to 10,000 and a supported target kind. Squads must commit to that kind and program. | Publish the DAO, number, target, kind, receipt program, value and decision slot. |
| SetWeight | An unused receipt and the same number and value rules. | Publish the named target's weight with zero target kind and program. |
| SetRate | The same rules as SetWeight, with a zero target key. | Publish the new mint rate. |
| Veto | A later passed decision of the same DAO names a passed, non-veto receipt by both key and number. | Change its status from 1 to 2, preserving every other field, including padding. |

The shared rules require two signers, six distinct accounts, a live receipt owned by this program, the exact stored instruction and the applicable decision and approval states. The first excluded slot is the expiry. The following properties refer to `decisions`, the opcode table called after the program checks the addresses.

- **OnlyIf and Works.** For each supported opcode a lean-svm `Attempt` succeeds exactly when the independent conditions hold. Success includes the runtime's acceptance of the changes. The [account-count proof](dispatch/Percolator/DecisionTheorems/Calls.lean) also covers attempts with too few accounts.
- **Effect.** The [action proofs](dispatch/Percolator/DecisionTheorems/Actions.lean) decode the result with the pinned Incentives reader. Only the receipt data changes. These four rows make no CPI. Applying a decision to Incentives is a separate instruction.
- **Existence.** [Four concrete witnesses](dispatch/Percolator/DecisionTheorems/Examples.lean) establish a successful call for every action. The examples construct inputs to the post-authentication interface. The signed tests exercise the external addresses.

The [aggregate check](dispatch/Percolator/DecisionTheorems/All.lean) rejects dependencies on axioms beyond the three standard Lean axioms. The [entry promise](dispatch/Percolator/DecisionAudit/Entry.lean) covers every opcode of `dispatch`. A successful three-account call must carry exactly 41 bytes and opcode 4. Every other success must first pass `authenticate` and then run the decision table on that state. None of the four decision opcodes can succeed through the reservation path.

## What Lean proves about proposal history

The [consumer contract](https://github.com/aeyakovenko/percolator-lean/blob/26b0e06d26e6dd5a732229a7dab22d486603645c/Percolator/Incentives/Proofs/TargetOnce.lean#L22-L50) is `Percolator.Incentives.GovernanceKeeps`. The [history promise](dispatch/Percolator/DecisionAudit/History.lean) quantifies over every state reached by `Percolator.GovernanceModule.dispatch` and every later state along a Lean-SVM `HistoryPath`. The starting chain must satisfy `StartsNew` and the program ID must differ from System. A history can include interleaved instructions by other programs, account cleanup and time passing. The two points can even fall within the same transaction.

| Consumer rule | Result |
|---|---|
| OneProposalPerNumber | Within one DAO, two records with the same proposal number must be the same account. The payload remains unchanged. Different DAOs may reuse numbers. |
| WhatPassedStays | A published receipt stays at its original address. A later veto may change its status from 1 to 2. A vetoed receipt stays vetoed and retains every other field. |

## From an instruction to a history step

[dispatchGovernanceKeeps](dispatch/Percolator/DecisionTheorems/DispatchHistory.lean) proves the promise directly. For each successful instruction of the deployed program, [the entry proof](dispatch/Percolator/DecisionTheorems/EntryAttempt.lean) derives an `Attempt` from the runtime step. The reservation route preserves the proposal set. On the decision route, the proof carries the actual stack left by authentication through [the row selector](dispatch/Percolator/DecisionTheorems/GuardedRows.lean) and [all four handlers](dispatch/Percolator/DecisionHandlers.lean). Weight and rate share one handler.

| Lean-SVM operation | What the proof derives |
|---|---|
| `GuardedRow.row`, `DslEvent.verifiedBody_eq` | Which handler ran after authentication and how its unrolled body relates to the DSL declaration. |
| `dsl_safe`, `dsl_bounded`, `Handler.ran_parsed` | The accounts seen, satisfied specs, successful query and computation, committed writes and absence of CPI within the handler. |
| [`dsl_unpack`](dispatch/Percolator/DecisionReads.lean) | The DAO, number and prior receipt fields used by the decision come from the accounts observed before the update. |
| `Saw.account`, `Wrote.written`, `Wrote.others` | The receipt is live, program-owned and 144 bytes long. Other accounts retain their contents. |
| [Typed record and subword lemmas](dispatch/Percolator/DecisionWrites.lean) | Publication decodes as a complete proposal. Veto changes only the status byte, including when the padding byte is nonzero. |

The [account proof](dispatch/Percolator/DecisionEffects.lean) turns these facts into a history step. The [history induction](dispatch/Percolator/DecisionHistory.lean) works with any fixed address function, even if external proposal numbers repeat or two inputs map to the same address. The [bridge](dispatch/Percolator/DecisionBridge.lean) uses the consumer's own live-record predicate and decoder.

The [build](scripts/incentives.cjs) verifies the pinned source and the extracted contract with SHA-256. It imports the definition block verbatim with its record dependencies, separately from the original governance implementation that shares the replacement's module name. The final theorem rejects dependencies outside the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Run the [dispatch commands](RUNTIME.md#dispatch-compatibility) to reproduce it.

## Runtime boundary

The [canonical address proof](dispatch/Percolator/DecisionTheorems/CanonicalHistory.lean) derives the receipt address for publication from the DAO and proposal number in the serialized accounts. The [stack proof](dispatch/Percolator/DecisionTheorems/StackValid.lean) preserves the transaction input through authentication. The handler reads the state the guard actually returned. A veto uses an existing live receipt.

The [external instruction proof](dispatch/Percolator/DecisionTheorems/OtherHistory.lean) tracks a balance invariant. Every adapter-owned account with a proposal header and the right length has lamports. Consequently an external credit cannot bring back a hidden proposal. Account cleanup removes only empty accounts. Failed instructions are absent from successful histories. The separate `after_step` result also covers refused attempts, which preserve the proposal view.

### What a successful reservation guarantees

[Reservation](dispatch/Percolator/DecisionAudit/Reservation.lean) starts at the three-account `dispatch` entry. It covers any successful reservation in the lean-svm transaction model. The sponsor must sign, the destination must be a different, empty System account and all inner calls must go to System. The reservation charges only the rent shortfall calculated from the modeled rent sysvar, including when the address was prefunded. When the payer contributes lamports, the payer account must have empty data. At instruction commit the adapter owns a blank 144-byte receipt. All other accounts except the payer retain their contents.

The [receipt check](dispatch/Percolator/DecisionAudit/Receipt.lean) derives the address from the tag `gvrp`, the DAO and the eight little-endian bytes of a proposal number in 1 through 4,294,967,295. The [proof](dispatch/Percolator/DecisionTheorems/Receipt.lean) decodes the actual seed table and applies the runtime's canonical address specification. The [reservation proof](dispatch/Percolator/DecisionTheorems/Reservation.lean) discharges the buffer and input bounds using the serialized transaction, then applies the lean-svm record creation theorem. These are necessary conditions and effects of success. We have not proved that every valid reservation succeeds.

### What authentication preserves

The [entry proof](dispatch/Percolator/DecisionTheorems/Entry.lean) connects the outer wrapper to the state returned by authentication. The [authentication proof](dispatch/Percolator/DecisionTheorems/Authentication.lean) restricts changes to memory to two scratch buffers totaling 320 bytes in the Lean runtime model. Account and instruction bytes, clock slot and CPI records are preserved. This is distinct from the compiler's reported sBPF stack frame.

[AuthenticationAddress](dispatch/Percolator/DecisionAudit/Authentication.lean) relates a successful guard to the original serialized input. The proposal must hold 354 bytes, the Squads approval at least 102, the vault transaction at least 391 and the receipt exactly 144. The key must be canonical for the market's DAO. Publication uses the market's proposal number. A veto uses the earlier number in the receipt, so a new veto ballot cannot redirect the receipt to its own number. These size requirements on successful calls do not check every binary read on every execution path.

### Remaining scope

The [inner trace proof](dispatch/Percolator/DecisionTrace.lean) remains a regression check. The deployed history theorem derives its own address and account preservation facts from the entrypoint. The [shared address check](dispatch/Percolator/DecisionAudit/Addresses.lean) compares the original key with the runtime's canonical address for the bytes decoded from its seed descriptors and saves the corresponding bump. Testing still covers the mapping from each of the six external MetaDAO and Squads seed tables to its intended fields. We rely on the lean-svm semantics for System and PDA operations. The [compiler report](results/governance-certification.txt) separates ELF refinement from the open read-bounds check. The runtime proofs do not certify Agave, the external programs or the economics of the markets.

Use a fresh program ID or separately establish that its existing records satisfy the initial invariant. No migration of old receipts is provided.

## Client sequence

1. Derive the receipt PDA under the adapter using the seeds `[b"gvrp", dao, proposal_number_le_u64]`. The number is the MetaDAO proposal number, in the range 1 through 4,294,967,295. The Squads transaction index is separate.
2. Commit this address in the Squads transaction. If the assigned number changes before initialization, the action must be rebuilt for the actual number. The adapter refuses the stale address.
3. Before execution, anyone can sponsor the blank PDA using [opcode 4](README.md#wire-format). If another sponsor already reserved it, check the owner, size, balance and blank header and reuse it. The System call covers only the missing rent. There is no close or refund instruction for reserved receipts.
4. Execute the passed action. A later veto names the original number and receipt. Its own ballot number must be higher. Applying or cancelling the change in Incentives is a separate call.

The [signed replay](results/governance-scope.txt) commits a second address throughout a fresh copy of a passed decision and checks rollback. It also exercises two DAOs with proposal 7. The [direct tests](results/decision-dsl.txt) include 308 comparisons on common inputs and 36 dispatch-only cases. A further 768 vetoes exercise every value of the padding byte for each action and check the full account contents. The [market tests](results/governance-dispatch.txt) cover all three actions and their vetoes in isolated local banks.

## TWAP is separate

[Compatibility tests](results/twap-authorities.txt) run the Rust and Lean TWAP initializers. Both reject the multisig created by the pinned Futarchy fixture. Both accept a simulated one-member version with all permissions and a seven-day delay. Two independent test authorities then exercise signed custody with Lean-created configurations. The [policy tests](results/twap-policy.txt) use a one-member Squads fixture to configure savings, buybacks and the COIN destination. They do not exercise another DAO's voting system. No funds or votes reached a public network.
