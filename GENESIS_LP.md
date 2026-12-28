# DAO custody and reuse of Genesis liquidity

This separate Lean-SVM program implements the DAO-owned LP branch of
[Genesis](GENESIS.md). Existing MetaDAO configurations keep the original
adapter. The external market engine is
[socialitehermit/percolator-futarchy at 3ad2b5e](https://github.com/socialitehermit/percolator-futarchy/tree/3ad2b5ed73fb6839b7a4323e68b5a395ae4c4542).
Custody calls the original engine and leaves its pricing, TWAP, decision
and LP redemption algorithms intact.

## The handoff

The winning insured GenesisEscrow plan identifies the LP and commits both
amounts. The book is the immutable identity of this DAO's LP. The address
derived from `["glp1", book]` signs for the COIN and quote token accounts.
The book keypair can initialize its account once. It has no withdrawal right.

1. Before voting, inspect the initialized book and its pinned realm, proposal
   and accounting program. Check the minimum share of COIN required to back a
   later proposal. The book records it before the vote, in basis points. Name
   its LP PDA as the mode 2 allocation recipient. Choosing that LP commits to
   this configuration. The winning amount and quote target still come from
   the election itself.
   Once the plan wins, any caller can trigger the claim to the PDA's COIN ATA.
2. The selected accounting program transfers **settled net surplus** after
   market obligations and insurance have been covered. Each transfer assigns
   the smaller of the new receipt and the remaining quote gap to liquidity.
   Excess stays pending in the same ATA. Unsolicited transfers and redeemed
   LP balances never increase the pending spending allowance.
3. Reaching the target in the treasury leaves the book in the funding phase.
   Launch opens the precommitted Hermit market and deposits exactly the voted
   COIN and quote. The program checks each vault's increase and both new
   market totals before recording the handoff. Failure rolls back the entire
   instruction, including market creation. The net amount already collected
   remains in custody for another attempt.
4. After handoff, every new net receipt goes to pending surplus. Closing
   the market or redeeming the LP does not restart funding. Both LP legs
   return exclusively to the canonical token accounts of the same PDA.
   The program records each winning reserve only when the corresponding
   token account increases by that exact amount.

Genesis participants choose the target and the shortfall policy. This
program handles the decision-market deposit. A plan permitting spot trading
before the minimum is reached does not unlock surplus or authorize a partial
decision-market deposit. There is no fixed reserve percentage.

## Net settlement from Percolator Core

[GenesisLPCore](dispatch/DecisionGov/GenesisLPCore.lean) is a separate program.
Pick its ID as the accounting program before the Genesis vote. In the local
profile the client calls it `CORE_SETTLEMENT`. Keep the same Core
`rewardRecipient` as the market's accounting authority. No new key has a
right to withdraw from Core.

The accounting authority must determine the distributable net amount **after**
all market obligations and insurance requirements. It signs the exact amount,
either directly or through its own program. Core only records accrued fees.
A signature authorizes a particular settlement but cannot prove that the
authority has calculated all liabilities correctly. An existing recipient
that is a PDA needs its controlling program to invoke this adapter. A market
whose fees already go to the standard Reward auction cannot send the same
fees here as well.

The caller creates the classic SPL ATAs for the transit PDA
`["net1", Genesis config, Core market]` under the adapter and for the DAO's
LP PDA. The unsigned builder `settle_core_net` constructs op 0 with a positive
u64 net amount in quote atoms. Core treats zero as a request for the whole
fee balance, so the adapter refuses zero.

1. Check the elected book, pinned Core, insured pool, DEX, market address
   and market generation, quote mint, vault and current reward recipient.
2. Invoke Core `ClaimReward` (21) with just the signed amount. Check the
   decrease of `rewardAccrued` and the exact increase of the transit ATA.
3. Invoke custody op 2 through the [signed CPI](dispatch/DecisionGov/GenesisLPSettlement.lean).
   It applies the Genesis split and transfers the tokens to the DAO. Check that
   the transit balance returns to its prior value and the treasury gains
   exactly the net amount. Failure in any step reverts the entire instruction.

No insurance, buffer or collateral withdrawal instruction is used. Unclaimed
fees stay in Core. The debit of the fee counter and the matching quote transfer
prevent spending a prior receipt or an unsolicited transfer as new income.
The authority remains responsible for never authorizing the same accounting
settlement twice against separate available fees.

This path uses the Lean Core MKTP/PDEX ABI, not Rust v16's domain-specific
insurance withdrawals. The layouts match the local insured Genesis profile.
The existing keypair fee replay does not exercise this adapter.

## Reusing the LP

The first proposal comes from the Genesis vote. On subsequent proposals
the same DAO supplies one decision market at a time. The funds are the
actual COIN and quote recovered from the winning conditional pool. Trading
can change both amounts. The program neither restores a historical ratio
nor replaces a loss with fresh surplus.

1. Use Hermit to create a proposal in the book's realm, then register a
   fresh campaign with instruction 8. The proposal clock starts when
   Hermit creates it. Support collection uses part of that window.
2. Participants contribute COIN with instruction 9. Each deposit creates
   a separate refund receipt. Only transfers credited by the program count.
   COIN supporting a campaign sits in a different ATA from the DAO's LP.
   Anyone can withdraw their own support before funding.
3. Call instruction 3 with that proposal and campaign once the LP has
   recovered both assets. It checks the total supported amount against
   `ceil(current mint supply × threshold in basis points / 10,000)`. The
   multiplication is split into quotient and remainder to fit a u64 supply.
   Genesis chooses the threshold, from 1 to 10,000 basis points. There is
   no default value. The live classic SPL mint supply at funding includes
   the DAO's own COIN and excludes tokens burned before funding.
4. Funding is permissionless. When several campaigns qualify, the first
   successful transaction gets the available position. Campaigns are
   independent and their balances are never added across records. Only
   the selected campaign becomes locked. A failed launch leaves support
   retractable. The same LP cannot be consumed again until both sides
   have returned from this decision.
5. Once Hermit records PASS or FAIL, each participant can use instruction
   10 to withdraw their deposit exactly once. A failed vote and an unresolved
   vote both have a zero proposal pass flag, so the program checks the
   market outcome. Refunds remain possible after a later launch. Neither
   the LP signer nor a proposal vote can use participants' COIN to trade.

This governs allocation of DAO liquidity. Hermit itself remains open to
other liquidity providers. If another provider already opened a particular
market or a proposal expired before funding, its unselected supporters
can withdraw. A sponsor still needs to fund SOL rent for each new market.

MetaDAO's [launch](https://github.com/metaDAOproject/programs/blob/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/programs/futarchy/src/instructions/launch_proposal.rs)
and [finalization](https://github.com/metaDAOproject/programs/blob/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/programs/futarchy/src/instructions/finalize_proposal.rs)
reuse a portion of spot liquidity. This profile uses Hermit's separate
decision markets and returns the recovered position directly to the DAO.
There is no spot AMM or fixed 50% draw in this profile.

## Payments after funding

A new payment order fixes the book, the destination token account, its
authority, the amount and the earliest eligible proposal number. A client
must display these fields before a vote. A successful payment consumes the
order and decreases the pending quote allowance by the same amount. Changing
the destination account or its owner invalidates the payment.

The local integration uses a distinct interpretation of the Hermit proposal
payload. The proposal carries action kind 0, target kind 255, target key equal
to the order account, receipt program equal to the LP PDA and new value equal
to the exact amount in quote atoms. The pinned Incentives AddTarget accepts
only target kinds 0 through 2. This convention adds no instruction to Hermit.
A normal rate, target, weight or veto vote has no spending authority here.
The proposal must be passed in the bound realm, created after the handoff
and after order registration. A rollover preserves the original cutoff
so it does not invalidate a passed but unpaid order.

## Client and storage

[Unsigned builders](scripts/genesis_lp.py) mirror the [dispatch table](dispatch/DecisionGov/GenesisLP.lean).
A sponsor supplies rent for the system-owned LP PDA and creates the classic
SPL ATAs. Use fresh program-owned, zeroed, signer accounts for the book and
orders. Create the pinned proposal and call launch in the same transaction
so the permissionless market opener cannot be taken first. The client returns
both instructions in order with `propose_and_launch`. The proposal must be
a fresh 144-byte account owned by the governance program. The LP PDA pays
for the separate market account. A later `propose_expense` takes an order
and a different proposal key.

| Op | Instruction | Relevant authority |
|---|---|---|
| 0 | Register book and support threshold | Fresh book signer before Genesis sealing |
| 1 | Claim elected COIN | Winning plan and program-derived LP |
| 2 | Receive net quote | Accounting program's market-specific signer |
| 3 | Open and fund both sides | LP signer, elected quantities or recovered pair and qualified campaign |
| 4 / 5 | Redeem base / quote | LP signer, fixed treasury destinations |
| 6 | Create payment order | Fresh order signer, no spending right |
| 7 | Execute payment | Matching post-launch PASS and unspent order |
| 8 | Register support campaign | Fresh campaign signer, valid proposal |
| 9 | Pledge COIN | Supporter and fresh receipt signers |
| 10 | Refund COIN | Original supporter and unspent receipt, resolved if active |

The 336-byte book stores an eight-byte GLP1 header, then the config,
realm, first proposal, accounting program and two mints at offsets 8, 40,
72, 104, 136 and 168. Little-endian u64 fields at 200, 208, 216, 224,
232 and 240 hold phase (0 registered, 1 funding, 2 governed), planned COIN,
quote target, quote committed toward the target, pending surplus and first
eligible governance proposal ID. Committed quote is historical after launch.
The current proposal sits at 248, the recovered COIN and quote balances at
280 and 288, the immutable threshold at 296 and the active campaign at 304
(the Genesis config is the initial placeholder once the first market opens).
Older local 248-byte accounts require a fresh registration for this build.
Campaign and receipt accounts are 80 bytes each. Their first eight bytes
hold CMP1 or RCP1/RCP2. The following fields are book, proposal, pledged
total for a campaign or campaign, supporter, amount for a receipt. The stake
vault is the COIN ATA of the PDA derived from `["stk1", campaign]`.
The 120-byte order stores QOR1 or consumed QOR2, book, destination, authority,
amount and first proposal ID at offsets 0, 8, 40, 72, 104 and 112.

## Build profile

With the same pinned compiler and Percolator checkout used for dispatch,
run `node scripts/incentives.cjs ../percolator-dispatch ../svm-dispatch --genesis-lp`.
Both binaries use local program IDs and target sBPF v3.

| Program | ELF bytes | Compiler refinement | Read bounds |
|---|---:|---|---|
| [Genesis LP custody](build/dispatch-profile/genesis_lp.so) | 72,440 | Certified | Uncertified |
| [Core settlement adapter](build/dispatch-profile/genesis_lp_core.so) | 12,040 | Certified | Uncertified |

A deployment must bind the intended program identities in the
[Lean profile](dispatch/DecisionGov/GenesisLPCommon.lean),
[settlement helper](dispatch/DecisionGov/GenesisLPSettlement.lean) and client.

The [local compiler report](results/genesis-lp-certification.txt) records
the SHA-256 and the strict compiler output for each completed build. The
separate read-bounds checker reports its result independently. Compiler
refinement does not establish the correctness of the signed amount,
external programs or the end-to-end economic behavior.

The previous [signed keypair replay](INTEGRATION.md#a-genesis-dao-with-a-native-decision-market)
covers a different flow. It provides no execution evidence for this program.
