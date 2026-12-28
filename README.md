# Percolator Meta Lean

**v0.13.0 is a local prototype of governance for Percolator on Solana.** This independent project tests two paths.

- **New DAO.** [Genesis](ESCROW.md) lets depositors elect a complete COIN allocation, claim from a PDA-controlled vault and burn unclaimed tokens after expiry. The [native market experiment](INTEGRATION.md#a-genesis-dao-with-a-native-decision-market) pairs claimed COIN with settled fees from the same insured market to seed Hermit's PASS and FAIL pools in LiteSVM. The earlier MetaDAO launch remains a separate test.
- **Existing DAO.** A MetaDAO decision can add an incentive target, change a target’s weight or change the mint rate. A later decision can veto a pending change. [Integration tests](INTEGRATION.md) cover all three actions and their veto paths in isolated LiteSVM banks.

The new [Genesis LP custody program](GENESIS_LP.md) receives net surplus from the accounting program selected at Genesis. It opens the first decision market with the DAO's LP and enables voted payments only once both deposits have settled. Later proposals can reuse the recovered pair one at a time after supporters lock the share of COIN supply elected in Genesis. The Core adapter relies on the current reward recipient to authorize the net amount. The LiteSVM results above cover the earlier experiment with a keypair as LP. The custody program has no execution results yet.

Insured Genesis uses Percolator's full Core program. A ballot records nominal deposits into the [insurance pool](INSURANCE.md). A withdrawal pays the value of the receipt, which can fall to zero. All tokens and signers are disposable. No programs were deployed and no transaction was sent to a public network.

The [function inventory](PORTING.md) covers all 431 Rust functions outside tests. Of these, **309 (71.7%)** have been compared with Lean on finite inputs. The [22,516 matching rows](results/differential.txt) include instruction builders, account formats, insurance pricing, residual rewards, Genesis voting schedules, TWAP bid books and auction math. The remaining 122 functions have partial implementations. The counts give equal weight to a helper and an entire instruction. They measure test coverage by function.

### Original program instructions

Six Lean binaries exercise [33 of 67 active instruction tags](RUNTIME_COVERAGE.md) across five of the six original Rust programs. The two subledger binaries are separate test profiles loaded at the same address in independent banks. Tags count once even when only some paths have been tested.

The [original replay](results/compare-programs.txt) covers 343 signed transaction outcomes. The [insurance and custody replays](RUNTIME.md#insurance-pool) compare another 148 records using the same Rust v16 engine. TWAP now has [34 initialization comparisons](results/twap-authorities.txt) and [70 policy comparisons](results/twap-policy.txt). The custody suite also replays 22 cases for each of two independently initialized authorities.

| Program | Signed execution | Boundary |
|---|---|---|
| [Distribution](DISTRIBUTION.md) | All six tags. [208 signed cases](results/distribution-lifecycle.txt) cover allocation, sealing, claims and expiry. | [Promises and proof limits](DISTRIBUTION.md#verification-boundary) · [Review scope](results/distribution-surface.txt) |
| [Genesis Vote](dispatch/DecisionGov/GenesisVoteDispatch.lean) | All seven tags. [291 signed lifecycle cases](results/genesis-lifecycle.txt) and [98 assertion cases](results/genesis-assertions.txt) compare Rust and Lean. | [Handler proofs and replay limits](RUNTIME.md#genesis-vote). A [second run](results/genesis-distribution.txt) uses Lean Distribution and Rust Subledger. |
| [Subledger](DecisionGov/SubledgerProgram.lean) | Vote lock and unlock, principal present or cleared | Legacy 96-byte positions cannot retain a lock. |
| [Insurance pool](DecisionGov/InsuranceProgram.lean) | Create the pool, take custody, deposit, redeem, recapitalize and hand off to TWAP | One live asset and both policies. [Losses and yield](results/insurance-loss.txt) are synthetic changes between signed transactions. |
| [TWAP](DecisionGov/TwapProgram.lean) | Initialize the config and [auction book](results/twap-book-init.txt), change six settings through Squads, accept and return custody. | [Lean-initialized custody](results/twap-authorities.txt) uses a one-member Squads fixture with a seven-day timelock. Terminal recovery, bids, auction execution and on-chain buybacks remain outside this profile. |
| [Market Controller](DecisionGov/MarketProgram.lean) | Initialize a one-asset market through a signed CPI to the original Rust v16 program | The [local replay](RUNTIME.md#v16-market-initialization) compares all 2,987 account bytes after substituting the six authority keys. CI uses the recording callee and checks the encoding. |

The [typed governance module](dispatch/Percolator/GovernanceModule.lean) uses Lean-SVM's `Handler` DSL with the `dispatch` ABI in Percolator Lean at `26b0e06`. The [governance test](INTEGRATION.md) builds the decision producer and original Incentives consumer in a separate directory. The older four-program profile remains available for regression tests.

For the active interface, read the [four decision contracts and their assumptions](GOVERNANCE.md) alongside the [local audit surface](results/governance-surface.txt). The dispatch build runs the strict lean-svm `--certify` driver for the [governance binary](build/dispatch-profile/governance_module.so) and upstream Incentives. The [certification report](results/governance-certification.txt) separates compiler refinement from read bounds.

### Trading after Genesis

Two depositors used their recovered collateral to trade five contracts each in [three signed LiteSVM tests](INSURANCE.md). Both posted 100 units of mock quote at an entry price of 100. At a closing price of 110 the long withdrew 150 and the short withdrew 50. At 90 the payouts reversed. At 100 each withdrew 100. Each close left zero open interest. The [test log](results/insured-genesis.txt) also shows the rejected withdrawal below initial margin and the subsequent DAO decisions.

### Same trades, different decisions

We replayed the same eight signed swaps under two sets of rules. The first proposal passed with the pinned MetaDAO v0.6.0 binaries. Under the [programs sampled from devnet](DEVNET.md), the proposal failed and the original provider kept the LP. The test compares two local runs with different durations, TWAP rules and thresholds.

### What is written in Lean?

[GenesisEscrow](DecisionGov/Insured.lean) and [DecisionGov](Percolator/GovernanceModule.lean) compile from Lean 4 to sBPF v3 with LeanSVM. The models, proofs and compiler entrypoints are Lean too. Node.js runs the builds, Python drives signed transactions in LiteSVM, and the local explorer uses HTML and JavaScript. MetaDAO, Squads and SPL Token run as external programs. The tests load the complete Lean Core and Insurance programs from the pinned Percolator revision. Only a subset of the available instructions is exercised.

The [verification workflow](.github/workflows/verify.yml) rebuilds all seven checked-in binaries from Lean and compares the resulting binaries byte for byte to the committed files. The insurance job builds the original Rust engine and subledger for an independent comparison. [Rebuild instructions](INSURANCE.md#reproduce) cover Lean Core and Insurance. A separate [workflow](.github/workflows/rebuild-core.yml) rebuilds Core and checks it against Percolator’s manifest.

## Genesis and DAO-owned liquidity

The [signed insurance test](results/insured-genesis.txt) starts with one million COIN and 100,000 units of mock quote. Depositors vote 65,000 to 35,000 on competing allocations of the entire supply. The same plan wins with no loss and with simulated losses of 20% and 100%. In a separate 50/50 tie, both owners can redeem their remaining shares after the deadline. All COIN stays locked because no plan won. The original [refundable election](results/escrow-and-dao.txt) and [tie](results/escrow-tie.txt) still run separately.

In the pinned v0.6.0 test a volunteer pairs 100,000 claimed COIN with 10,000 mock USDC. After eight swaps and the first approval, the provider voluntarily contributes both assets and Squads deposits them under DAO control. The second market runs on this DAO-owned position. Eight more swaps lead to the second vote, allowing Squads to redeem into its treasury. The provider's contribution includes an extra 5,499.867781 COIN to restore the desired deposit after trading.

Read [the election rules](GENESIS.md), [program instructions and test assumptions](ESCROW.md) and [the off-chain liquidity choices](DecisionGov/Strategy.lean). The preexisting DAO adapter remains independent of this new-DAO experiment.

## Existing DAO adapter

The [dispatch adapter](dispatch/Percolator/GovernanceModule.lean) reserves a unique receipt address per DAO and proposal number. A veto changes the status of the original receipt. [The Lean proof](GOVERNANCE.md) derives both Incentives rules from successful executions of the four governance opcodes in Lean-SVM. It checks the reads, computation and committed write for each handler. The trace starts with a fresh program and assumes the outer address check for publications and the [reservation and frame conditions](GOVERNANCE.md#runtime-boundary). The historical entrypoint profile uses caller-selected receipt addresses and is excluded.

The [typed producer](dispatch/Percolator/GovernanceModule.lean) and [original adapter](DecisionGov/Adapter.lean) publish a 144-byte `GVRP` proposal account. A separate Incentives instruction applies each change or cancels it before activation. We keep MetaDAO specific to this producer. Incentives binds one governance program and one realm at initialization. [Two simulated DAOs](results/governance-scope.txt) use the same adapter with separate configurations. Each can set its own rate. Both cross-DAO applications and a different program are rejected. The original TWAP custody policy has its own [Squads requirements](INTEGRATION.md#governance-boundaries).

| Decision | Adapter opcode | Incentives apply | Incentives veto |
|---|---:|---:|---:|
| Add a target | 0 | 9 | 11 |
| Change a target’s weight | 1 | 12 | 10 |
| Change the mint rate | 2 | 4 | 8 |

The decision profile replaces the governance producer only in a local four-ELF bundle. It preserves the proposal account format consumed by Incentives. It does not implement the original coin-voting instructions, patch the upstream checkout or migrate any deployed DAO. Each proposal 7 scenario runs in a fresh bank. Proposal 8 tests a veto in another bank populated with the pending state. See [the exact test boundaries and commands](INTEGRATION.md).

For the separate Genesis path, see [the example election](results/genesis-election.txt) and [the voluntary LP test](results/genesis-handoff.txt), where the same COIN mint reaches the decision markets.

## Reproduce

Use Lean 4.36.0, Node 22 or later and Git. From this directory run

```sh
node scripts/test.mjs
```

The runner fetches the pinned lean-svm sources into `.lake/packages/lean-svm` on first use. For an offline run, pass a local, clean checkout of that commit as the first argument. The test builds the eight imported LeanSVM modules and local modules under `build/test`, checks proofs and guards, and runs the adapter on mock CPI account buffers. No package installation or RPC is required with a checkout and the included fixture. A Lake project is provided for development.

### Compiled adapter

The included `build/DecisionGov.so` is an experimental, non-certified LeanSVM build. After `node scripts/test.mjs`, run `node scripts/compile.mjs` with the same checkout argument if applicable. This builds the compiler modules and runs the standard `compileEntrypoint` with its normal validation gates. The compiler module cache is local to `build/test`. Use a fresh unpacked copy for a clean build. Genesis has its own entrypoint. Use `node scripts/compile.mjs --escrow` for its binary.

With Python 3.13 and `solders==0.29.0` in an isolated environment, run `python -B scripts/replay_sbf.py` for the direct adapter test. That test alone disables signature verification in its local VM to supply synthetic signer flags. The separate signed integration in `scripts/bridge.py` enables signature verification and uses Squads to generate the vault and ephemeral signer privileges.

The original entrypoint build of the adapter is 9,480 bytes. The compiler reports 1,143 instructions and a 184-byte stack frame. Its SHA-256 is `1f03a788fe06ad102c9d5923ed0bbe62f1e7751defba2783445bf3a7cdb2aa6d`. The profile builder checks this digest and verifies the other three programs against the pinned upstream manifest.

### Independent checks

- Run `node scripts/check-layout.mjs /path/to/percolator-lean` with the pinned commit present in Git. This compares the 12 fields, offsets, sizes and consumer reads for all three actions and vetoes with the original source.
- With `@solana/web3.js@1.98.4` available to Node, run `node scripts/fixture.cjs`. The exported `buildWeightAction` constructs the inner instruction and public addresses. The self-test compiles a v0 message and verifies the saved byte vectors. The surrounding Borsh fixtures are synthetic. The helper never signs or sends a transaction.
- After the minimal build, run `LEAN_PATH=build/test lean Proofs.lean` in a POSIX shell to inspect the axioms of the listed theorems. In PowerShell use `$env:LEAN_PATH=(Resolve-Path build/test).Path` and then `lean Proofs.lean`.
- See [the Rust comparison procedure](INTEGRATION.md#compare-the-rust-and-lean-models) to check the inventory and compare selected functions with the original Rust code.

The weight example uses proposal 7 and Squads transaction 42. Publication at slot 12,000 emits a 500 bps weight for the configured target. In the consumer model, epoch 21 retains 300 bps and epoch 22 uses 500 bps. The example reserves 7,200 bps in total. These are test inputs only.

## Genesis Lab

The included browser simulation retains the v0.2 first-deposit model. For a second provider joining an existing pool, see `DecisionGov/TopUp.lean` and `results/genesis.txt`. The arithmetic for that case differs from a donation pooled before launch.

Open `build/Genesis-Lab.html` locally. Its Spanish controls explore a first deposit for an independent DAO. All data stays in the browser. The page includes 2,583 results computed by Lean and independently checked by a second calculation. A single total represents both sources of eligible USDC once received. To regenerate the page after the test build, run

```sh
node scripts/explorer.mjs
node scripts/test-explorer.mjs
```

The second command exercises the page logic in a DOM stub across 27,783 input combinations. A separate command accepts whole COIN, settled USDC and received voluntary USDC. For example, run `LEAN_PATH=build/test lean --run GenesisDemo.lean 100000 3000 7000` in a POSIX shell. In PowerShell set `$env:LEAN_PATH=(Resolve-Path build/test).Path` and run `lean --run GenesisDemo.lean 100000 3000 7000`.

### Assumptions and results

In this example both assets have six decimals. The test fixes ten COIN per USDC, a deposit cap of 10,000 USDC, a separate 100 COIN stake and a minimum allocation of 50,000 COIN plus 5,000 USDC for the conditional markets. These numbers illustrate the mechanism. They do not prescribe a launch price, threshold or token allocation.

| Available COIN | Eligible USDC | Candidate spot pair | Half backing both outcomes | Model result |
|---:|---:|---:|---:|---|
| 100,000 | 0 | 0 / 0 | 0 / 0 | Missing quote |
| 100,000 | 3,000 | 30,000 / 3,000 | 15,000 / 1,500 | Spot possible, 7,000 USDC short for the decision |
| 100,000 | 10,000 | 100,000 / 10,000 | 50,000 / 5,000 | Meets reserve test |
| 100,000 | 3,000 + 7,000 received | 100,000 / 10,000 | 50,000 / 5,000 | Same result after delivery |

`Genesis.lean` models the first deposit only. It uses integer lots, caps both sides by available funds, and rounds the number of required lots up. `assess` reports what the balances would support. `planDeposit` is a conservative optional policy that waits when only spot is feasible. It has no control over the opening of the perpetuals market. A subsequent proposal needs independent observation of the pool, stake, DAO and draft status. The model does not cover trading, price impact, token fees, subsequent deposits or market quality.

Balances must be disjoint, settled, already spendable and earmarked for this LP. Only a claimed COIN allocation and actually available quote count. Insurance principal, outstanding liabilities, unrealized surplus and pledges have no influence on the plan. The model proves this property of the supplied fields. It cannot establish their provenance. It never assumes that Genesis produces excess cash or permits redirecting it. No second token is required by the existing-DAO adapter.

### What remains open

- Who may sign the first deposit before a proposal can pass, and when does this authority expire?
- Who owns the resulting position, and are voluntary contributions donations or redeemable LP shares? The demo models donations already received by the DAO.
- If the pool is too small, should perps open under fixed parameters, or wait? Who sets the depth and stake floors? Keep this decision separate from the arithmetic.
- Evidence flags simulate verified facts. A production integration must establish each one from authenticated accounts, including the same provider on both assets and control of the position. The adapter does not execute this funding plan.

### Why these distinctions matter

In the pinned [launchpad](https://github.com/metaDAOproject/programs/blob/2671486a2ee34f11c7e55c0b2042c7185c7ed27f/programs/launchpad/src/instructions/complete_launch.rs#L303-L320), one fifth of the final raise, rounded down, goes to the futarchy AMM. The [launch signer](https://github.com/metaDAOproject/programs/blob/2671486a2ee34f11c7e55c0b2042c7185c7ed27f/programs/launchpad/src/instructions/complete_launch.rs#L492-L525) supplies the assets and requests the Squads vault as position authority. The [provider instruction](https://github.com/metaDAOproject/programs/blob/2671486a2ee34f11c7e55c0b2042c7185c7ed27f/programs/futarchy/src/instructions/provide_liquidity.rs#L117-L136) writes the provider key to the position. Our conservative scenario assumes a DAO vault capable of signing directly and requires both identities to match. This route is hypothetical. We have not established that it is available on a live deployment.

The first deposit requires at least 100,000 quote base units in this source version. [Proposal launch](https://github.com/metaDAOproject/programs/blob/2671486a2ee34f11c7e55c0b2042c7185c7ed27f/programs/futarchy/src/instructions/launch_proposal.rs#L86-L106) halves both spot balances, rounding down, before checking the configured minimums. The [launchpad sets both minimums to zero](https://github.com/metaDAOproject/programs/blob/2671486a2ee34f11c7e55c0b2042c7185c7ed27f/programs/launchpad/src/instructions/complete_launch.rs#L400-L404). Our preflight requires at least one raw unit of each asset even in that case. Passing a configured minimum says nothing about whether depth is economically adequate.

## Authorization and effects

1. A new Percolator incentive configuration would bind `govProgram` to the adapter program and `govRealm` to the DAO address. The DAO can use its own governance token. The distributor retains its separate mint requirements. Existing configurations that trust another program do not switch automatically.
2. For a new action, the proposal fixes the output account, action parameters and an exclusive publication deadline in slots. In the dispatch profile, derive the [canonical output](GOVERNANCE.md) from the DAO and intended proposal number. Allocate it with opcode 4 before executing the decision. Its 144 bytes start blank. A veto reuses the original account.
3. MetaDAO runs the decision markets and computes the outcome. The adapter accepts the recorded `Passed` result only. It never accepts a price or an outcome supplied as instruction data. During the Squads CPI, the Squads proposal must still be `Approved`, with exactly one approval by that DAO. The transaction-specific ephemeral signer and vault zero must both sign.
4. The adapter checks the derived addresses and the single instruction recorded in the Squads vault transaction. A new receipt records the MetaDAO proposal number, the voted action and the CPI slot as `votingEndSlot`. The proposal number differs from the Squads transaction index. The `snapshotSupply` and `yesVotes` fields are zero because this path uses decision markets.
5. Incentives checks the receipt, the application deadline and the rules for that action. Rate and weight changes use an applied-proposal PDA. An added target serves as its own marker. Publication can succeed while application is refused.
6. Adapter opcode 3 requires a later passed decision by the same DAO identifying the original receipt and proposal number. It changes only the receipt’s status from passed (1) to vetoed (2). The separate Incentives veto must still match a pending change and arrive before activation. The adapter does not close receipts.

## Wire format

Dispatch opcode 4 takes a signing, writable sponsor, a writable receipt PDA and the System program. Its 41 bytes are the opcode, the 32-byte DAO key and the proposal number as a little-endian u64. The table below applies to the four decision opcodes 0–3.

| # | Account | Role |
|---|---|---|
| 0 | V | Squads vault 0, signer |
| 1 | E | Squads ephemeral signer 0 for T, signer |
| 2 | F | MetaDAO proposal, 354 bytes, read only |
| 3 | S | Squads proposal, read only |
| 4 | T | Squads vault transaction, 424 bytes for an add, 391 otherwise, read only |
| 5 | P | Adapter-owned proposal, writable, fresh for publication or existing for veto |

The common instruction prefix occupies 49 bytes. Byte 0 selects the operation. Bytes 41–48 hold the first invalid slot for this call. Integers are unsigned and little-endian. New weights and rates range from 0 to 10,000 basis points.

| Opcode | Bytes 1–32 | Bytes 33–40 | Total length |
|---|---|---|---:|
| 0 | Rewarded account key | Initial weight | 82 |
| 1 | Registered `IncentiveTarget` account key | New weight | 49 |
| 2 | All zero | New mint rate | 49 |
| 3 | Original proposal account key | Original proposal number | 49 |

Opcode 0 also carries the target kind (0–2) in byte 49 and the receipt program key in bytes 50–81.

This profile accepts only the stored, direct Squads message with static keys `[V,E,P,adapter,F,S,T]`, two signers, one writable signer, one writable non-signer, one instruction at program index 3, account indexes `[0,1,4,5,6,2]`, one ephemeral signer, and no address lookups. The stored Borsh layout differs from the compact create-transaction instruction. Other layouts are deliberately out of scope.

## Test boundaries

- `Percolator/GovernanceModule.lean` exposes the compiled entrypoint for `DecisionGov/Adapter.lean`. `Policy.lean` proves checks on the publication and veto predicates. Those proofs do not establish the origin of arbitrary buffers or correctness of a compiled binary.
- `Wire.lean` encodes and decodes the published format. `Schedule.lean` independently models the arithmetic and deadlines for the weight example. The replay marker is modeled for one specific pair of config and proposal. This pure model runs independently of the integration with the compiled consumer.
- `Replay.lean` passes serialized input through the entrypoint, compares the output byte-for-byte and exercises failure cases. The fixture emulates the state **during** the authorized call and assumes runtime-provided signer flags and ownership. It does not create a live proposal or settle markets.
- `Bootstrap.lean` is a separate liquidity preflight. It halves actual spot reserves, checks stake and configured minima, and also requires both sides to be positive even when the configured minima are zero. Its shortfall is in raw units. It neither raises funds nor authorizes a Genesis handoff. Genesis allocations and voluntary contributions count only after liquidity reaches the pool. The insurance fund is never an input.

## Before integration

Before a live deployment, compare program identities and binaries, test the configured executor and proposal accounts, and review the slot window, veto rules, rent funding and cleanup. The local tests assume the decision DAO has the intended members and permissions. A DAO launch still needs a policy for who controls the first LP position and what happens if funding falls short.

## Source pins

- [Percolator Meta Rust reference](https://github.com/aeyakovenko/percolator-meta/tree/d1a147cc36d3302fc2115d77a8adae7b4fa87241) and [porting inventory](PORTING.md)
- [Percolator proposal layout](https://github.com/aeyakovenko/percolator-lean/blob/8504f03c9fceba94c1f2bf6dcb0d2b74b3236329/Percolator/Governance/Impl/Layout.lean) and [ApplyWeight](https://github.com/aeyakovenko/percolator-lean/blob/8504f03c9fceba94c1f2bf6dcb0d2b74b3236329/Percolator/Incentives/Impl/ApplyWeight.lean)
- [LeanSVM](https://github.com/aeyakovenko/lean-svm/tree/f2dc7945dbd2af8a30c18a4a1fa6e33911d49995)
- [MetaDAO v0.6.0](https://github.com/metaDAOproject/programs/tree/2671486a2ee34f11c7e55c0b2042c7185c7ed27f/programs/futarchy/src) · `FUTARELBfJfQ8RDGhg1wdhddq1odMAJUePHFuBYfUxKq`
- [Squads v4](https://github.com/Squads-Protocol/v4/tree/6d5235da621a2e9b7379ea358e48760e981053be/programs/squads_multisig_program/src) · `SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf`
