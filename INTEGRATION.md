# DecisionGov v0.13.0 · Local integration evidence

## Two Percolator revisions

The [dispatch revision](https://github.com/aeyakovenko/percolator-lean/tree/26b0e06d26e6dd5a732229a7dab22d486603645c) uses `Percolator.GovernanceModule.dispatch` and `Percolator.Incentives.entry`. Our [typed replacement](dispatch/Percolator/GovernanceModule.lean) imports the consumer's original `GovProposal` layout. It emits a 144-byte record. Run the [dispatch build and replay](RUNTIME.md#dispatch-compatibility) to test both programs under the compiler pinned by that revision. This build has its own binary digests and cache. The tests load the same selected pair in the decision and veto banks.

### What the DSL covers

The [receipt rules and proofs](GOVERNANCE.md) cover the dispatch producer. Before publishing a decision, reserve the address for the intended DAO and proposal number using opcode 4. This separate three-account allocation runs a Lean-SVM System call. The other four opcodes each take six accounts.

The replacement uses `accounts`, `Handler`, `Query`, `Scalar`, `Writes`, `Handler.entry`, `unroll_entry` and `CheckedDispatch`. Four opcodes route to three handlers. Weight and mint rate share a handler, with an additional zero-target requirement on mint rate. The stored Squads message, approval and proposal bindings, account owners, signers, sizes, expiry, value limits and receipt update are declared inside these handlers. A successful instruction also emits a DSL event.

[Six kernel-checked lemmas](dispatch/Percolator/DecisionProofs.lean) establish `Bounded` reads and `Safe` writes for the three declared updates. [The execution proof](dispatch/Percolator/DecisionHandlers.lean) uses them to derive the receipt update from a successful opcode-table run. The [history theorem](dispatch/Percolator/DecisionTheorems/DispatchHistory.lean) proves the two Incentives rules for every reachable state of a fresh adapter deployment and every continuation in the Lean-SVM history model. Economic correctness and binary certification are outside its scope.

[The direct comparison](results/decision-dsl.txt) uses synthetic signer flags in LiteSVM. It compares the old adapter with the typed producer across all six accounts, including the unchanged state on refusal. It ignores log and numeric error differences. A separate check exercises the typed producer's veto across all padding values. The [signed Squads and MetaDAO integration](results/governance-dispatch.txt) is a separate test.

Canonical address checks for Futarchy and Squads run in a separate read-only Lean-SVM guard before dispatch. [The pinned DSL seed type](https://github.com/aeyakovenko/lean-svm/blob/dea58dfc7b09bc3f39b1624c7b47a2e7fb626cc5/LeanSVM/Verify/DslPdaSeeds.lean) takes a four-byte tag and up to three keys or eight-byte words. The external programs use variable-length seeds, including the eleven-byte transaction prefix and a one-byte index. The guard reuses [the six shared address derivations](DecisionGov/Identities.lean) and checks the stored bumps. The [entry proof](dispatch/Percolator/DecisionTheorems/Entry.lean) shows that the guard must succeed before the decision table runs successfully on the non-reservation path. The [reservation proof](GOVERNANCE.md#what-a-successful-reservation-guarantees) checks the canonical receipt address, the System CPI target and the committed rent and account effects. Signed tests exercise the six external address checks.

The four-program regression profile below pins the earlier `entrypoint` ABI. Its Core and Insurance binaries are independent of the dispatch test.

DecisionGov translates passed MetaDAO v0.6.0 decisions into the 144-byte `GVRP` account that Percolator Incentives reads. The local experiments use LiteSVM, disposable keys and mock assets. They require no Solana RPC. No live deployment or audit is claimed.

### Optional comparison with native futarchy

The [signed comparison](scripts/compare_futarchy.py) runs two separate configurations of the same Incentives binary in LiteSVM. [Percolator Futarchy](https://github.com/socialitehermit/percolator-futarchy/tree/3ad2b5ed73fb6839b7a4323e68b5a395ae4c4542) by socialitehermit runs both conditional pools and settles its own proposal. Our adapter verifies MetaDAO's decision during Squads execution. Both can schedule a rate of 8,000 bps using a 144-byte proposal. Incentives pins its governance program and realm at initialization. The test starts a fresh bank for each scenario.

The native test follows the [upstream instruction layout](https://github.com/socialitehermit/percolator-futarchy/blob/3ad2b5ed73fb6839b7a4323e68b5a395ae4c4542/litesvm-tests/src/lib.rs#L218-L435). It uses a single liquidity provider, two classic SPL mints without freeze authority, a 50-slot window and a 5% hurdle. A trade in PASS changes the outcome. Equal prices, one-sided funding and no funding produce FAIL. The program also accepts one raw unit of each asset, which does not guarantee useful trading depth. The MetaDAO test reuses the signed rate and veto scenarios. The trading paths and elapsed slots differ, so [these results](results/governance-alternatives.txt) establish compatibility for SetRate only. They make no comparative cost claim.

After the [dispatch build and fixtures](RUNTIME.md#dispatch-compatibility), supply the [pinned external binary](https://github.com/socialitehermit/percolator-futarchy/blob/3ad2b5ed73fb6839b7a4323e68b5a395ae4c4542/build/futarchy_gov.so). The script checks its SHA-256 against the [published manifest](https://github.com/socialitehermit/percolator-futarchy/blob/3ad2b5ed73fb6839b7a4323e68b5a395ae4c4542/programs.json). The dispatch CI job downloads the pinned binary for both tests. The repository does not bundle it. Run with Lean 4.36.0 on the path.

```sh
python -Bs scripts/compare_futarchy.py ../percolator-futarchy/build/futarchy_gov.so
python -Bs scripts/genesis_futarchy.py ../percolator-futarchy/build/futarchy_gov.so
```

### A Genesis DAO with a native decision market

[This signed replay](scripts/genesis_futarchy.py) tests the first SetRate decision in a new realm using Hermit's conditional markets. The existing MetaDAO route keeps its own adapter, Squads execution and separate Incentives configuration. No deployed configuration is switched.

1. Three depositors put 100,000 units of mock quote into a single Lean Core insurance pool. The winning GenesisEscrow plan gets 65,000 votes against 35,000. It allocates all 1,000,000 fixed COIN in shares of 60%, 25% and 15%. The last recipient is the nominated treasury and sole LP. Its elected terms specify 100,000 COIN, a 10,000 quote floor and a wait policy.
2. During that vote, [two traders](scripts/genesis_fee_quote.py) open and close 60,000 contracts on the **same insured market** at a price of 100. A 10 bps opening fee per side yields 12,000 quote. The designated collector claims those fees after both traders exit. The replay checks the receipts, closed positions, fee balance and insurance cash. It rejects claims by another signer, overpayment and reuse. This uses Lean Core's reward account. The Rust v16 insurance surplus and TWAP custody flows are separate.
3. After claims, [the Lean budget](scripts/GenesisLiquidity.lean) checks the actual award, balance and collected fees. In this example the signers reserve 1,000 for obligations and 1,000 for a buffer. They offer one lot at the elected amounts. With one more raw unit due, only 9,999.999999 quote remains. The harness waits before creating a decision proposal. The two reserve amounts are test assumptions.
4. With enough quote, the signers submit one 951-byte transaction that creates the proposal in a blank account, opens a market, transfers 10,000 quote from the collector to the treasury and funds both legs. The treasury keeps 50,000 uncommitted COIN. A request for one extra quote atom on the last leg reverts all five instructions. Realm setup, minting, Genesis claims and account allocation happen earlier.
5. The [recorded outcomes](results/genesis-futarchy.txt) include both exits. Equal prices lead to FAIL and return the full seed. Buying PASS with 4,000 quote schedules 8,000 bps at epoch 2. The test opens Incentives pools for epochs 1 and 2. For the target with 3% weight, the mint cap falls from 300 to 240 after PASS and stays at 300 after FAIL. The [treasury exit](scripts/genesis_lp_exit.py) then pays 71,428.571429 COIN and 14,000 quote. The trader receives the remaining 28,571.428571 COIN and 1,000 unspent quote. Both vaults empty. Repeated LP claims fail. Depositors subsequently redeem under the existing insurance rules, with 0.001 quote left for permanently locked shares.

The engine accepts conditional liquidity directly. This example creates no spot pool or ICO. Depth, pricing and trading demand are assumptions. Trading changes the treasury's holdings. A fresh decision needs its own funding.

**Trust boundary.** The treasury and collector use separate disposable keys. Mode 2 records the intended treasury. Enforcing DAO custody through a program signer and binding the reserve policy to that signer remain open work. The Lean proofs cover the off-chain lot calculation and when it must wait. They do not attest to balances, identify liabilities or certify the external engine. This experiment covers SetRate only, with a separate reward mint. It does not exercise a TWAP handoff.

### Governance boundaries

The [TWAP compatibility test](results/twap-authorities.txt) checks both initializers against a local multisig created by Futarchy, followed by simulated configurations. It compares 22 custody transactions per disposable authority across Rust and Lean, each using its own initializer. No alternative governance program voted in this test.

The pinned [Incentives initializer](https://github.com/aeyakovenko/percolator-lean/blob/26b0e06d26e6dd5a732229a7dab22d486603645c/Percolator/Incentives/Impl/Init.lean#L49-L67) sets one governance program and one realm. The [scope test](scripts/governance_scope.py) runs two simulated MetaDAO markets in separate LiteSVM banks. Both use the same adapter and the same proposal number. Each runs eight signed swaps followed by settlement and Squads execution. The two receipts move into one consumer bank. [Each DAO can schedule its own rate](results/governance-scope.txt) for epoch 22 (8,000 and 6,500 basis points). Both cross-DAO applications and a mismatched program are rejected.

A DAO using the supported MetaDAO and Squads formats can reuse the adapter program with its own realm in a separate Incentives configuration. A different governance system needs a compatible producer that authenticates its own decisions and owns the expected proposal accounts. This test covers two local MetaDAO fixtures. It does not test a different provider or a live DAO.

The [Rust TWAP initializer](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L641-L669) separately requires the named authority to control the Squads configuration and be its only all-permissions member. It enforces a delay of at least a week. The test uses a disposable member in this role. The two-member, zero-delay Squads fixture used to approve incentive receipts does not satisfy this custody policy. The two demonstrations use separate multisigs. Checking the configured key and the Squads structure alone does not prove that the key belongs to a deployed Futarchy program.

## What changes in the local governance profile?

[Percolator/GovernanceModule.lean](Percolator/GovernanceModule.lean) exposes the pinned entrypoint signature and calls [DecisionGov.Adapter](DecisionGov/Adapter.lean). The standard non-certified LeanSVM build produces `build/DecisionGov.so` with 9,480 bytes, 1,143 instructions and a 184-byte stack frame. Its SHA-256 is `1f03a788fe06ad102c9d5923ed0bbe62f1e7751defba2783445bf3a7cdb2aa6d`.

[select-governance.mjs](scripts/select-governance.mjs) checks the upstream proposal layout and creates a separate manifest in `build/decision-profile/`. It copies DecisionGov as `governance_module.so` alongside the original `incentives_module.so`, `insurance_module.so` and `percolator.so`. The latter three must match the pinned upstream sizes and hashes. The governance test checks the producer and consumer bytes and exercises those two programs with Squads and MetaDAO. The insurance and trading tests exercise Insurance and Core separately.

Compatibility covers the proposal account format for the actions below. The adapter accepts an authenticated Squads call and does not implement the old coin-voting opcodes. The profile leaves the upstream repository and any live configuration untouched.

## Which decisions reach Incentives?

[governance.py](scripts/governance.py) tests each action and outcome in a separate bank. Proposal 7 uses Squads transaction 42. A failed proposal leaves the receipt blank and Incentives rejects application. A passed proposal publishes the receipt, then a separate transaction schedules the change for epoch 22. Duplicate application and a veto without a second successful decision are refused.

| Proposal 7 | Apply instruction | Pending state | Incentives veto |
|---|---|---|---|
| Add target | 9 | Third target at 500 bps, reserve 7,500 bps | 11 closes the target and restores the reserve |
| Set weight | 12 | 300 to 500 bps, reserve 7,200 bps | 10 clears the pending weight and restores the reserve |
| Set mint rate | 4 | 8,000 bps | 8 clears the pending rate |

Proposal 8 uses Squads transaction 43 and adapter opcode 3 to reference the original receipt and proposal number. Each veto outcome starts in a **fresh bank** with new test liquidity. The test copies the payer, pending Incentives configuration, receipt, target and application marker where present. It recreates the voting environment. This tests the same DAO identity across fixtures without simulating an uninterrupted DAO history.

A failed veto leaves the receipt unchanged. A successful veto changes its status to 2. Incentives must then cancel the matching change before its activation epoch. The test checks restoration of the configuration, closure or restoration of the affected target, and rejection of a second veto or reapplication. The [wire reference](README.md#wire-format) distinguishes the two programs’ opcodes.

## Can a new DAO open its first decision?

In the pinned LiteSVM fixture, a fresh creator and payer signed `initialize_dao`. Futarchy created the DAO, both spot token accounts and a Squads multisig. The mock Squads global configuration and treasury were preloaded. This test says nothing about admission to the hosted launchpad, listing in a UI or the configuration of a deployed program.

The example uses two local SPL mints with six decimals, called COIN and USDC here for readability. The DAO sets minimum reserves for the conditional markets at 50,000 COIN and 5,000 USDC, plus 100 COIN staked separately. The test uses real local mint, liquidity, stake and launch instructions. It supplies an active Squads proposal, a question and empty conditional vaults as synthetic starting data for this experiment.

| Path | What happened |
|---|---|
| One LP brings 100,000 COIN and 10,000 USDC together | The first decision opened. |
| One LP brings 30,000 COIN and 3,000 USDC | The spot pool opened. The proposal stayed in draft with an insufficient-liquidity error. |
| A second LP offers 7,000 USDC with a 70,000 COIN maximum | The transaction was rejected. The first position and the second provider’s balances were unchanged. |
| The second LP raises that maximum by one raw base unit | The second deposit and launch succeeded. The residual spot pool retained the extra raw unit. |

The program calculates the base amount of a subsequent deposit as `floor(quoteIn × baseReserve / quoteReserve) + 1`. The additional unit is 0.000001 COIN for this mint. The second provider gets its own position. Someone who contributes quote before the first deposit can instead transfer it to the initial provider, which must control both token accounts. A donation, a redeemable LP position and a protocol allocation are different arrangements.

The standalone first-deposit test observed the 100,000 raw quote floor. With a six-decimal mint this is 0.1 quote token. It also checked the recorded position when the requested authority was the DAO vault but a different provider signed. This fixture recorded the provider's key. No ability to withdraw under a different authority was assumed or tested.

These results do not determine when perpetual trading should open, whether Genesis generates surplus, or who can authorize spending it. No insurance balance enters the experiment.

## How does the weight example settle?

The full market test uses a fresh in-memory bank for each outcome, signature validation enabled, with temporary locally generated payer, LP, executor, staker and trader keys. The transaction history cache is disabled so the programs themselves handle replays. The test clock and initial balances are simulated.

1. Start with a synthetic DAO, globally configured two-member multisig and empty conditional vaults. The DAO has vote and execute rights. A disposable executor stands in for the initiate and execute member.
2. Have Squads create vault transaction 42 and an active proposal. Its serialized transaction must match all 391 bytes expected by the adapter after substituting the local account addresses.
3. Fund spot through a signed LP deposit, initialize Futarchy proposal 7 and stake. One-unit shortfall checks exercise the stake and both reserve floors. The negative reserve controls temporarily change only the local accounting snapshot, then restore it before the valid launch. The separate two-LP experiment above tests a real underfunded deposit.
4. Launch the proposal and verify the split of spot reserves. Split trader collateral and execute eight signed conditional swaps per scenario. Advance the test clock and compare the on-program price observations against an independent calculation. The signed histories leave the oracle fields to Futarchy throughout.
5. Finalize and redeem through the Conditional Vault program. Check conservation of each underlying asset, fees and stake. With the configured 300 bps margin, the higher PASS average leads to approval. Reversing the test history leads to FAIL.
6. On PASS, Squads supplies the two required PDA signer privileges via CPI. The adapter writes the expected 144-byte account naming the target and 500 bps. The proposal becomes Executed. Repeating execution fails. On FAIL, Squads refuses execution and the output stays blank.

`results/signed-markets.txt` reports each outcome. CU numbers describe individual local transactions, vary with account addresses and include the invocations within that transaction. The standalone adapter cost in `direct.txt` excludes Squads. The cost in the signed test includes the Squads instruction and the adapter CPI.

The two-member multisig in this weight test is a fixture. The separate new-DAO test executes actual initialization.

## When does the weight take effect?

The [signed weight test](results/signed-percolator.txt) uses two independent runs with fresh local accounts. It configures Incentives to trust the adapter and the DAO as its realm. It creates a mint, initializes a distributor and registers two targets. The voted target is the PDA of the registered incentive account. This test lets the pending change activate.

| Step | Observed result |
|---|---|
| FAIL | The output stayed blank. Percolator rejected op 12. |
| PASS | Proposal 7 published a weight of 500 bps, with the current weight still 300 bps. |
| ApplyWeight | The exact receipt went to op 12 in a second transaction. The reserve moved from 7,000 to 7,200 bps and Percolator created the application marker. |
| Epoch 21 | Opening the pool retained the active 300 bps and set a cap of 300 raw units. |
| Epoch 22 | Opening the pool applied 500 bps and set a cap of 500 raw units. |
| Repeated application | The wrong target and replay were rejected. Closing one slot early failed. Closing at slot 12,400 succeeded. Applying the expired receipt still failed after marker closure. |

The included `build/incentives_module.so` is 61,208 bytes. Its SHA-256 matches the pinned Percolator manifest, `f2673806f4453375fffeb4320de7bd0bf233f88a46b91967ab9697278054214e`. The emitter runs lowering, the normal spill checks, optimizer validation, register allocation validation, program refinement checks and ELF readback. It emits the instruction stream before the optional peephole pass, matching the upstream bytes. A local proof certificate was not generated.

These tests cover incentive configuration. They do not establish governance of the risk engine, fees, oracle or market opening.

## Reproduce

Use the repository root and the versions in [verify.yml](.github/workflows/verify.yml). The commands assume Python 3.13 in an isolated environment, Git, Node 22 and Lean 4.36.0. Start with the included binaries. Fetch the pinned [MetaDAO test fixtures](https://github.com/metaDAOproject/programs/tree/2671486a2ee34f11c7e55c0b2042c7185c7ed27f), prepare a local Percolator checkout and run the isolated profile.

```sh
python -m pip install --only-binary=solders solders==0.29.0
python -Bs scripts/fixtures.py --download
git init -q build/upstream
git -C build/upstream fetch --quiet --no-tags --depth=1 https://github.com/aeyakovenko/percolator-lean.git 8504f03c9fceba94c1f2bf6dcb0d2b74b3236329
git -C build/upstream checkout --quiet --detach FETCH_HEAD
node scripts/select-governance.mjs build/upstream
python -Bs scripts/governance.py --profile build/decision-profile
```

The fixture loader refuses hash mismatches. Omit `--download` to verify existing fixtures offline. The pinned files are `tests/fixtures/squads_multisig.so`, `verifiable-builds/futarchy.so` and `verifiable-builds/conditional_vault.so`. These checks establish repository provenance only.

To rebuild both local programs and the original Incentives consumer, use a clean [LeanSVM checkout](https://github.com/aeyakovenko/lean-svm/tree/f2dc7945dbd2af8a30c18a4a1fa6e33911d49995). The consumer build checks the output against [programs.json](https://github.com/aeyakovenko/percolator-lean/blob/8504f03c9fceba94c1f2bf6dcb0d2b74b3236329/programs.json). The compiler cache lives under `build/test`. Use the same checkouts when resuming.

```sh
node scripts/test.mjs /path/to/lean-svm
node scripts/compile.mjs /path/to/lean-svm
node scripts/compile.mjs /path/to/lean-svm --escrow
node scripts/incentives.cjs build/upstream /path/to/lean-svm
node scripts/select-governance.mjs build/upstream
python -Bs scripts/verify.py --with-lean --with-percolator
python -Bs scripts/governance.py --profile build/decision-profile
```

See [Core and Insurance rebuild instructions](INSURANCE.md#reproduce) for the other two upstream binaries.

## Compare the Rust and Lean models

Run the Lean tests first to populate `build/test`. The comparison needs `rustc` with Rust 2021 support on the path. Use the clean [Rust reference](https://github.com/aeyakovenko/percolator-meta/tree/d1a147cc36d3302fc2115d77a8adae7b4fa87241) and parser versions from the verification workflow.

```sh
python -m pip install --only-binary=:all: tree-sitter==0.25.2 tree-sitter-rust==0.24.0
git init -q build/original
git -C build/original fetch --quiet --no-tags --depth=1 https://github.com/aeyakovenko/percolator-meta.git d1a147cc36d3302fc2115d77a8adae7b4fa87241
git -C build/original checkout --quiet --detach FETCH_HEAD
python -Bs scripts/parity.py build/original --check
python -Bs scripts/differential.py build/original
```

The first Python script checks the generated [porting inventory](PORTING.md) against the pinned source. The second compiles selected original Rust functions and compares their output with Lean on the same inputs. See [the recorded comparison](results/differential.txt). Matching those cases does not demonstrate equivalence of the full programs, their account validation or their execution on Solana.
