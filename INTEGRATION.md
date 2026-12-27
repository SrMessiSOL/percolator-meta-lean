# DecisionGov 0.3 · Local integration evidence

The same Lean adapter publishes one incentive-weight decision from a MetaDAO proposal. This build exercises three separate experiments and preserves their transcripts in `results/`. No RPC, deployed accounts, private wallet or real assets were used. No live binary equivalence or audit is claimed.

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

## Does a market outcome reach the adapter?

The full market test uses a fresh in-memory bank for each outcome, signature validation enabled, with temporary locally generated payer, LP, executor, staker and trader keys. The transaction history cache is disabled so the programs themselves handle replays. The test clock and initial balances are simulated.

1. Start with a synthetic DAO, globally configured two-member multisig and empty conditional vaults. The DAO has vote and execute rights. A disposable executor stands in for the initiate and execute member.
2. Have Squads create vault transaction 42 and an active proposal. Its serialized transaction must match all 391 bytes expected by the adapter after substituting the local account addresses.
3. Fund spot through a signed LP deposit, initialize Futarchy proposal 7 and stake. One-unit shortfall checks exercise the stake and both reserve floors. The negative reserve controls temporarily change only the local accounting snapshot, then restore it before the valid launch. The separate two-LP experiment above tests a real underfunded deposit.
4. Launch the proposal and verify the split of spot reserves. Split trader collateral and execute eight signed conditional swaps per scenario. Advance the test clock and compare the on-program price observations against an independent calculation. The signed histories leave the oracle fields to Futarchy throughout.
5. Finalize and redeem through the Conditional Vault program. Check conservation of each underlying asset, fees and stake. With the configured 300 bps margin, the higher PASS average leads to approval. Reversing the test history leads to FAIL.
6. On PASS, Squads supplies the two required PDA signer privileges via CPI. The adapter writes the expected 144-byte account naming the target and 500 bps. The proposal becomes Executed. Repeating execution fails. On FAIL, Squads refuses execution and the output stays blank.

`results/signed-markets.txt` reports each outcome. CU numbers describe individual local transactions, vary with account addresses and include the invocations within that transaction. The standalone adapter cost in `direct.txt` excludes Squads. The cost in the signed test includes the Squads instruction and the adapter CPI.

The tests exercise one narrow use of governance. They do not implement the entire Percolator Meta design. The two-member multisig in the trading test is a fixture. The separate new-DAO test executes actual initialization. These experiments do not claim a single uninterrupted deployment from DAO creation onward.

## Did Percolator apply the published decision?

Yes, in two independent runs with fresh local accounts. See [the signed run](results/signed-percolator.txt). The test configures the Percolator Incentives program to trust the adapter and the DAO as its realm. It creates a mint, initializes a distributor and registers two targets. The voted target is the PDA of the registered incentive account. The test uses the program's own instructions for these operations.

| Step | Observed result |
|---|---|
| FAIL | The output stayed blank. Percolator rejected op 12. |
| PASS | Proposal 7 published a weight of 500 bps, with the current weight still 300 bps. |
| ApplyWeight | The exact receipt went to op 12 in a second transaction. The reserve moved from 7,000 to 7,200 bps and Percolator created the application marker. |
| Epoch 21 | Opening the pool retained the active 300 bps and set a cap of 300 raw units. |
| Epoch 22 | Opening the pool applied 500 bps and set a cap of 500 raw units. |
| Repeated application | The wrong target and replay were rejected. Closing one slot early failed. Closing at slot 12,400 succeeded. Applying the expired receipt still failed after marker closure. |

The included `build/incentives_module.so` is 61,208 bytes. Its SHA-256 matches the pinned Percolator manifest, `f2673806f4453375fffeb4320de7bd0bf233f88a46b91967ab9697278054214e`. The emitter runs lowering, the normal spill checks, optimizer validation, register allocation validation, program refinement checks and ELF readback. It emits the instruction stream before the optional peephole pass, matching the upstream bytes. A local proof certificate was not generated.

These transactions change the incentive weight only. They do not prove that the risk engine, fees, oracle or initial opening of a perpetual market are under governance.

## Reproduce

Use Python 3.13 with `solders==0.29.0` in an isolated environment. The adapter is provided in the archive. To fetch the three public test binaries from the exact [MetaDAO repository revision](https://github.com/metaDAOproject/programs/tree/2671486a2ee34f11c7e55c0b2042c7185c7ed27f), then verify their individual SHA-256 hashes and run the offline scenarios, use

```sh
python -B scripts/fixtures.py --download
python -B scripts/verify.py --with-percolator
```

Only the first command downloads files. Existing, mismatched files are refused. The pinned files are `tests/fixtures/squads_multisig.so`, `verifiable-builds/futarchy.so` and `verifiable-builds/conditional_vault.so`. Their repository provenance is verified. Whether each binary corresponds to the latest source revision, or a currently deployed program, is outside the test.

For a full source rebuild with Lean 4.36.0, Git and Node, use the clean checkouts pinned in the README. The consumer recipe uses the upstream module as written and checks the resulting ELF against [programs.json](https://github.com/aeyakovenko/percolator-lean/blob/8504f03c9fceba94c1f2bf6dcb0d2b74b3236329/programs.json). The local compiler driver uses the normal validation gates and does not produce a formal build certificate.

```sh
node scripts/test.mjs /path/to/lean-svm
node scripts/compile.mjs /path/to/lean-svm
node scripts/check-layout.mjs /path/to/percolator-lean
node scripts/incentives.cjs /path/to/percolator-lean /path/to/lean-svm
python -B scripts/verify.py --with-lean --with-percolator
```

The module cache is local to `build/test`. Keep the same checkouts when resuming. The program hash is checked again before loading a consumer. The optional full test requires the exact 61,208-byte binary and refuses substitutes.
