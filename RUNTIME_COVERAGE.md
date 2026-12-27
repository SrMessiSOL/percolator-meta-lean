# Signed instruction coverage

**22 of 67 Rust instruction tags (32.8%)** have a signed Lean and Rust comparison in local LiteSVM banks. Each tag counts once per program, regardless of how many cases ran. This measures the breadth of testing. It does not measure overall completion or establish equivalence for all inputs.

The denominator comes from the six program entrypoints in [percolator-meta at `d1a147cc36d3`](https://github.com/aeyakovenko/percolator-meta/tree/d1a147cc36d3302fc2115d77a8adae7b4fa87241). It excludes unused numbers, library helpers and instructions sent to the external v16 engine. The [function inventory](PORTING.md) and the [Percolator Lean governance adapter](INTEGRATION.md) use different units and are tracked separately.

| Rust program | Compared | Tags with signed comparisons | Other active tags |
|---|---:|---|---|
| [distribution](port/distribution.md) | 0/6 | None | 0, 1, 2, 3, 4, 5 |
| [genesis-vote](port/genesis-vote.md) | 2/7 | 5, 6 | 0, 2, 3, 4, 7 |
| [market-controller](port/market-controller.md) | 1/12 | 1 | 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11 |
| [residual-distributor](port/residual-distributor.md) | 0/7 | None | 0, 1, 2, 4, 5, 6, 7 |
| [subledger](port/subledger.md) | 9/14 | 3, 4, 5, 6, 7, 8, 10, 11, 13 | 0, 1, 2, 9, 12 |
| [twap-program](port/twap-program.md) | 10/21 | 0, 2, 4, 5, 6, 10, 12, 14, 15, 16 | 3, 7, 8, 9, 11, 13, 17, 18, 19, 20, 21 |

## Executed paths

Each row requires at least one accepted transaction reaching that Lean handler. The paired replay checks the result and selected accounts against the original Rust program. Some handlers run through a signed cross-program invocation. A rejection alone does not count.

| Program | Tag | Rust dispatch | Lean handler | Binary | Evidence |
|---|---:|---|---|---|---|
| genesis-vote | 5 | [`IX_ASSERT_EXECUTED`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/genesis-vote/src/lib.rs#L427) | [`GenesisVote.assertExecuted`](dispatch/DecisionGov/GenesisVote.lean) | [GenesisVote.so](build/GenesisVote.so) | [Test](scripts/genesis_assertions.py) · [Result](results/genesis-assertions.txt) |
| genesis-vote | 6 | [`IX_ASSERT_BOOTSTRAP_ENDED`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/genesis-vote/src/lib.rs#L428) | [`GenesisVote.assertBootstrapEnded`](dispatch/DecisionGov/GenesisVote.lean) | [GenesisVote.so](build/GenesisVote.so) | [Test](scripts/genesis_assertions.py) · [Result](results/genesis-assertions.txt) |
| market-controller | 1 | [`IX_INIT_MARKET`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L674) | [`MarketProgram.dispatch`](DecisionGov/MarketProgram.lean) | [Market.so](build/Market.so) | [Test](scripts/compare_programs.py) · [Result](results/compare-programs.txt) |
| subledger | 3 | [`IX_INIT_INSURANCE_POOL`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L1320) | [`InsuranceSetup.init`](DecisionGov/InsuranceSetup.lean) | [InsurancePool.so](build/InsurancePool.so) | [Test](scripts/insurance_v16.py) · [Result](results/insurance-v16.txt) |
| subledger | 4 | [`IX_INSURANCE_DEPOSIT`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L1321) | [`InsurancePoolProgram.flow`](DecisionGov/InsurancePoolProgram.lean) | [InsurancePool.so](build/InsurancePool.so) | [Test](scripts/insurance_v16.py) · [Result](results/insurance-v16.txt) |
| subledger | 5 | [`IX_INSURANCE_WITHDRAW`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L1322) | [`InsurancePoolProgram.flow`](DecisionGov/InsurancePoolProgram.lean) | [InsurancePool.so](build/InsurancePool.so) | [Test](scripts/insurance_v16.py) · [Result](results/insurance-v16.txt) |
| subledger | 6 | [`IX_SET_VOTE_LOCK`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L1323) | [`SubledgerProgram.setVoteLock`](DecisionGov/SubledgerProgram.lean) | [Subledger.so](build/Subledger.so) | [Test](scripts/compare_programs.py) · [Result](results/compare-programs.txt) |
| subledger | 7 | [`IX_ACCEPT_OPERATOR`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L1324) | [`InsuranceSetup.accept`](DecisionGov/InsuranceSetup.lean) | [InsurancePool.so](build/InsurancePool.so) | [Test](scripts/insurance_v16.py) · [Result](results/insurance-v16.txt) |
| subledger | 8 | [`IX_HANDOFF_TO_TWAP`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L1325) | [`InsuranceCustody.transfer`](DecisionGov/InsuranceCustody.lean) | [InsurancePool.so](build/InsurancePool.so) | [Test](scripts/insurance_custody.py) · [Result](results/insurance-custody.txt) |
| subledger | 10 | [`IX_ASSERT_NO_PRINCIPAL`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L1329) | [`SubledgerProgram.assertPrincipal`](DecisionGov/SubledgerProgram.lean) | [Subledger.so](build/Subledger.so) | [Test](scripts/compare_programs.py) · [Result](results/compare-programs.txt) |
| subledger | 11 | [`IX_ASSERT_PRINCIPAL`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L1330) | [`SubledgerProgram.assertPrincipal`](DecisionGov/SubledgerProgram.lean) | [Subledger.so](build/Subledger.so) | [Test](scripts/compare_programs.py) · [Result](results/compare-programs.txt) |
| subledger | 13 | [`IX_INSURANCE_WITHDRAW_FULL`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L1334) | [`InsurancePoolProgram.flow`](DecisionGov/InsurancePoolProgram.lean) | [InsurancePool.so](build/InsurancePool.so) | [Test](scripts/insurance_v16.py) · [Result](results/insurance-v16.txt) |
| twap-program | 0 | [`IX_INIT_CONFIG`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L578) | [`TwapProgram.initConfig`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/twap_authorities.py) · [Result](results/twap-authorities.txt) |
| twap-program | 2 | [`IX_RECONFIGURE`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L579) | [`TwapProgram.reconfigure`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/compare_programs.py) · [Result](results/compare-programs.txt) |
| twap-program | 4 | [`IX_SET_RESERVED_FLOOR`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L580) | [`TwapProgram.setReservedFloor`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/compare_programs.py) · [Result](results/compare-programs.txt) |
| twap-program | 5 | [`IX_INIT_BOOK`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L582) | [`TwapProgram.initBook`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/twap_book_init.py) · [Result](results/twap-book-init.txt) |
| twap-program | 6 | [`IX_SET_RESERVE`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L583) | [`TwapProgram.changeBook`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/compare_programs.py) · [Result](results/compare-programs.txt) |
| twap-program | 10 | [`IX_SET_COIN_SINK`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L587) | [`TwapProgram.setCoinSink`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/twap_policy.py) · [Result](results/twap-policy.txt) |
| twap-program | 12 | [`IX_SET_BID_FEE`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L589) | [`TwapProgram.changeBook`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/compare_programs.py) · [Result](results/compare-programs.txt) |
| twap-program | 14 | [`IX_SET_ECONOMICS`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L591) | [`TwapProgram.setEconomics`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/twap_policy.py) · [Result](results/twap-policy.txt) |
| twap-program | 15 | [`IX_ACCEPT_FROM_SUBLEDGER`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L592) | [`TwapProgram.accept`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/insurance_custody.py) · [Result](results/insurance-custody.txt) |
| twap-program | 16 | [`IX_RETURN_TO_SUBLEDGER`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L593) | [`TwapProgram.recover`](DecisionGov/TwapProgram.lean) | [Twap.so](build/Twap.so) | [Test](scripts/insurance_custody.py) · [Result](results/insurance-custody.txt) |

## Limits and reproduction

The [runtime tests](RUNTIME.md) use disposable keys and a simulated clock. Subledger is split across two binaries. Insurance tests cover one live asset with restricted account layouts. The [loss and surplus cases](results/insurance-loss.txt) inject market changes between signed instructions. Custody tests keep the Rust v16 engine. The replays do not compare numeric Solana error codes or prove deployment readiness.

The [generator](scripts/runtime_coverage.py) reads the pinned Git objects, checks the reviewed mapping for Lean definitions and linked files, and looks for comparison results in saved logs. Run the linked tests to refresh the evidence. With the original repository in `build/original`, verify this table with the command below. Omit `--check` to regenerate it.

```sh
python -Bs scripts/runtime_coverage.py build/original --check
```
