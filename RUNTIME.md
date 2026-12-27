# Signed runtime tests

The [Rust inventory](PORTING.md) counts functions. The [instruction inventory](RUNTIME_COVERAGE.md) tracks 33 of 67 original instruction tags exercised in six separately compiled Lean binaries. A local bank supplies initialized accounts, simulated time and disposable keys. The transactions use signature verification. Testing a tag establishes coverage of the cases listed below. No deployment, RPC or user funds are needed.

| Program | Original tag | Test evidence |
|---|---|---|
| Distribution | 0–5 | [Six Handler instructions](DISTRIBUTION.md) cover creation, allocation, sealing, claims and expiry. |
| Genesis Vote | 0, 2, 3, 4, 5, 6, 7 | [All active instructions](#genesis-vote) run in the same ELF, including the two read-only assertions. |
| Subledger | 6 | Both signers must authorize a position lock change. The test compares the entire account after success and after rejection. |
| Subledger | 10, 11 | A pool with no remaining owner claims and a principal-backed pool have separate predicates. The program checks the canonical key and bump for all seven seed schemes. |
| Subledger insurance | 3, 7 | Create a current 272-byte Genesis pool with an explicit schedule and transfer all three insurance and administration roles to its PDA. |
| Subledger insurance | 4, 5, 13 | Fund a new or existing position and redeem part or all of the principal. Tag 13 binds the signature to the expected principal and last deposit slot. |
| Subledger insurance | 8 | The pool signs an instruction for the pinned TWAP receiver. An owner with a live claim on surplus prevents the handoff. |
| TWAP | 0 | Create the 272-byte configuration and bind both PDA bumps, the DAO and Squads. The reserved floor starts at the maximum u128. |
| TWAP | 15, 16 | Import the protected principal, rotate three v16 roles and return them for a live owner exit or a Squads recovery. |
| TWAP | 2 | The auction share plus savings cannot exceed 10,000 bps. Reconfiguration clears the auction split carry and keeps the other two digits. |
| TWAP | 4 | After the initial floor is set, only unchanged or higher values are accepted. Returning to the unset sentinel fails. |
| TWAP | 5 | Initialize a 32-slot auction book after Squads approval. Set the reserve, round duration, fee, destination and cutoff. |
| TWAP | 6, 12 | The book must belong to this config. A zero reserve denominator and a bid fee increase are rejected. |
| TWAP | 10 | Set burn mode or a COIN destination with an optional cutoff. Reject escrow, settlement and holding as destinations. |
| TWAP | 14 | Set the savings and buyback shares, validate the savings authority and reset only the auction split carry. |
| Market Controller | 1 | The controller validates the retirement address and signs the nested instruction with its PDA. The callee receives the market signer and collateral mint. |

## Evidence and limits

- [Subledger](results/subledger-sbf.txt) covers 225 principal assertions and 40 lock cases. A 96-byte legacy position accepts the instruction and cannot retain a vote lock. The 104-byte and current formats store the bit. Signers in this fixture are test keypairs. The Genesis Vote program is not the caller in this test.
- [TWAP](results/twap-sbf.txt) runs a signed eight-swap history in each of two separate MetaDAO v0.6.0 banks. Approval allows Squads to set the floor. A negative vote leaves the original floor unchanged. Another 53 proposals use an independent one-member test multisig. These test the four setters and replay protection, not a real DAO's voting or timelock policy.
- [Controller CI](results/market-sbf.txt) uses [InitProbe](DecisionGov/InitProbeProgram.lean) to record the received keys and body. One case deliberately fails after writing so that the test can verify rollback. A [separate comparison](results/market-v16.txt) initializes a market using the Rust v16 engine. The Lean Core trading experiments use a separate program and account format.

The programs support a subset of the original wire format. The tests compare observable state and acceptance or rejection, without assuming exact Solana error numbers. Unsupported tags are rejected. Some account alias combinations are deliberately outside the implemented subset.

## Reproduce with the original compiler

Install the versions pinned in [Verify](.github/workflows/verify.yml). From the repository root in a POSIX shell run

```sh
node scripts/test.mjs
node scripts/compile.mjs
export LEAN_PATH="$PWD/build/test"
for target in subledger twap market initprobe insurance-pool; do
  lean -DwarningAsError=true --run scripts/emit-meta.lean "$target"
done
python -Bs scripts/fixtures.py --download
python -Bs scripts/subledger_sbf.py
python -Bs scripts/twap_sbf.py
python -Bs scripts/market_sbf.py
```

The Python harness checks outcomes and account bytes. Compute units can vary with temporary keys and PDA derivations. The workflow checks the generated ELF files against the committed binaries.

## V16 market initialization

[market_v16.py](scripts/market_v16.py) runs two LiteSVM banks with the same slot, market and collateral keys. Each bank creates a market account and initializes an SPL mint. One calls the Rust engine directly with a signing key. The other uses [Lean instruction bytes](scripts/MarketV16.lean) and the Lean controller, which signs the nested call with its PDA. Both reject a zero price, accept a price of 1,000 and refuse a second initialization. A refusal must leave the market unchanged.

The test checks owner, rent balance, header, mint, group id and all 2,987 data bytes. It substitutes the PDA for the original signer at the six authority keys before comparing. The engine is the [Rust commit](https://github.com/aeyakovenko/percolator-prog/tree/da64be639168b496833dd4c701607a94fcb06b6c) pinned by [percolator-meta](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/Cargo.toml). This comparison covers one instruction and one asset. It does not run the Rust controller or trade on the resulting market.

After the normal Lean build, run the following with cargo-build-sbf 3.1.14 and platform-tools v1.52 in a fresh build directory. The Rust engine stays outside the Lean package.

```sh
git init -q build/v16
git -C build/v16 fetch --depth=1 --no-tags https://github.com/aeyakovenko/percolator-prog.git da64be639168b496833dd4c701607a94fcb06b6c
git -C build/v16 checkout --detach FETCH_HEAD
(cd build/v16 && cargo build-sbf -- --locked)
export LEAN_PATH="$PWD/build/test"
python -Bs scripts/market_v16.py --program build/v16/target/deploy/percolator_prog.so
```

[Local results](results/market-v16.txt) include the binary hashes for that run. CI runs the encoding check and the [Rust builder comparison](scripts/v16_reference.rs) without compiling the external engine. The latter uses the pinned functions with lightweight account metadata and instruction types. It compares program ids, ordered keys, signer and writable bits, and data before message compilation.

## Comparing the three Lean and Rust programs in LiteSVM

[compare_programs.py](scripts/compare_programs.py) reruns the same signed fixtures in fresh banks with the same test keys. It loads each Lean program and then the corresponding original Rust program. [All 343 records matched](results/compare-programs.txt). A record includes the outer instruction, expected and verified acceptance or refusal, and the watched accounts before and after the transaction. Here the two market controllers sign using the same PDA, so the comparison needs no key substitution.

| Program | Records | Refusals | Accounts compared |
|---|---:|---:|---|
| Market Controller | 3 | 2 | One-asset v16 market |
| Subledger | 265 | 201 | Pool and, on lock instructions, position |
| TWAP | 75 | 56 | Configuration and bid book |

The TWAP count includes Squads replays and blocked execution after a failed vote. Some refusals occur before the inner instruction runs. These counts describe transaction outcomes, including repeated inputs. They do not increase the number of functions in the differential inventory. The tests exclude numeric error codes, transaction fees and compute units from the comparison.

To reproduce after the preceding v16 build, use the clean Rust checkout from the [inventory](PORTING.md) as `build/original`. [prepare_reference.py](scripts/prepare_reference.py) copies the pinned sources into a new workspace, limits the members to the five programs and accounting, drops dev dependencies and replaces the original machine-local dependency URL with the same v16 revision. Cargo updates the engine lockfile copy for these members before building with the locked graph. Run only with binaries from a trusted build. The local harness reports their hashes and does not authenticate arbitrary files.

```sh
python -Bs scripts/prepare_reference.py build/original build/v16 build/rust-meta
export CARGO_TARGET_DIR="$PWD/build/v16/target"
cargo metadata --manifest-path build/rust-meta/Cargo.toml --format-version 1 > /dev/null
for program in market-controller twap-program subledger genesis-vote distribution; do
  cargo build-sbf --manifest-path "build/rust-meta/$program/Cargo.toml" -- --locked
done
export LEAN_PATH="$PWD/build/test"
python -Bs scripts/compare_programs.py "$CARGO_TARGET_DIR/deploy"
```

## Insurance pool

[InsurancePool.so](build/InsurancePool.so) is a separate build of the Subledger insurance instructions. [The replay](scripts/insurance_v16.py) loads either this program or the original Rust Subledger at the same program address. Each local bank uses the original Rust v16 market engine and SPL Token. No second governance token is created by the insurance instructions.

The continuous case initializes a one-asset market, creates a Genesis pool and moves the insurance authority, insurance operator and asset administrator roles to its PDA. Two owners open positions with signed deposits. The first withdraws five atoms, the second exits, and the first then closes at the deposit deadline with a signed principal and slot snapshot. This case starts without pool or position accounts. It uses disposable mints, initialized collateral token accounts and test lamports.

| Step | First owner's principal | Second owner's principal | Total vault atoms |
|---|---:|---:|---:|
| First deposit | 35,184,372,088,955 | 0 | 35,184,372,088,955 |
| Second deposit | 35,184,372,088,955 | 1,001 | 35,184,372,089,956 |
| Partial exit | 35,184,372,088,950 | 1,001 | 35,184,372,089,951 |
| Second owner exits | 35,184,372,088,950 | 0 | 35,184,372,088,950 |
| First owner closes | 0 | 0 | 0 |

At par each atom corresponds to 1,000,000 share units. The first deposit exercises both words of the 128-bit share field. The withdrawal instruction debits the long side first. If the short side must also contribute, the program withdraws through the desired short debit and returns the excess to long before paying the owner. [Thirteen Lean theorems](DecisionGov/InsurancePar.lean) cover the integer calculations and conservation laws. The proofs assume successful transfers. They do not certify the compiled binary.

### Losses, recapitalization and surplus

[Share pricing](DecisionGov/InsuranceShares.lean) uses two 64-bit limbs for share counts and three for intermediate products. The program subtracts actual spending from each domain budget. Principal policy limits payouts to principal and excludes protocol surplus from the pricing balance. With-surplus policy prices incoming and outgoing shares against the whole live balance. The redemption removes the requested principal even when the actual payment is zero. A zero payment still requires a valid operator, and causes no engine or token call.

The [loss replay](scripts/insurance_loss.py) adjusts v16 budgets, spending, vault and mint supply between signed instructions. This isolates settled gains and losses from trading. The [80 comparisons](results/insurance-loss.txt) cover both policies, entries at different prices, a supply rescale of 25 bits and claims against a wiped generation. Amounts below are raw collateral atoms.

| Case | Owner payments | Final reserve |
|---|---|---:|
| Deposit 100, lose 40, second owner adds 53 | 60 and 52 | 1 |
| Deposit 99, lose 99, second owner adds 51 | 0 and 51 | 0 |
| Deposit 50 each, earn 31, principal policy | 50 and 50 | 31 |
| Same deposits and gain, with surplus | 65 and 65 | 1 |
| Deposit 100, earn 50, second owner adds 50, earn another 23, with surplus | 165 and 55 | 3 |

### TWAP initialization and policy

The [configuration replay](scripts/twap_authorities.py) compares account data, owner, rent and rollback. Both programs require the named authority to control the Squads configuration and be the sole member with all permissions. Both reject a delay of 604,799 seconds and accept 604,800. The two rent collector layouts, prefunded addresses, repeated initialization, an aliased payer and extra accounts are covered. Lean uses the same rent helper as the insurance pool, supporting thresholds 1.0 and 2.0. The two isolated authorities each reuse their [Lean-generated configuration](results/twap-authorities.txt) for the live custody replay.

The [policy replay](scripts/twap_policy.py) runs 68 Squads proposals and two direct calls without a vault signature in each implementation. It compares the changed bytes and rollback. With nonzero savings, tag 14 checks the SPL account's authority against the TWAP PDA. Like the pinned Rust setter, it does not check the mint at this stage. Tag 10 checks the COIN mint and excludes the book's custody addresses. These setters configure future transfers. No auction, burn or buyback executes in this test.

The [book initialization replay](scripts/twap_book_init.py) uses each program's own newly created configuration and a one-member test multisig. It checks all 5,996 book bytes, the signer, account ownership, rent and System calls. An early attempt must stop at Squads. A send cutoff exactly at the first round end is valid. With the same token on both sides, the two escrow accounts may coincide, but the COIN destination must be separate. The [signed results](results/twap-book-init.txt) include prefunding and rejected attempts. The tests supply the token accounts and simulate time.

A second replay keeps the same configuration and book throughout. It initializes the configuration, then executes three Squads proposals to create the book, change the economic settings and set the COIN destination. Each proposal is tried one second before its timelock and again at the exact release timestamp. It compares all four operations in separate Rust and Lean banks.

### Live custody

The [custody replay](scripts/insurance_custody.py) compares the Rust Subledger and TWAP pair with both Lean programs in separate banks. It uses the Rust controller, Rust TWAP initialization, Squads, v16 and SPL Token. A disposable member serves as the named authority. A live owner exit combines role rotation and redemption in one transaction. This test requests 400,000 compute units for that path on both implementations. The default 200,000 was insufficient for some account addresses. The [29 comparisons](results/insurance-custody.txt) include the seven-day timelock, all three roles, a protected floor greater than 2^64, a full owner exit, a public re-handoff and Squads recovery. Stale withdrawal snapshots and a redirected destination must roll back the rotations too. With surplus, the initial handoff requires all owner claims to be gone. Seven donated atoms and their unowned pricing shares remain in the test after the last claim.

The [live program](DecisionGov/InsurancePoolProgram.lean) requires a 272-byte pool, a fresh or current 120-byte position, one live asset at slot zero, no reservations and reconciled global insurance and domain balances. Deposits and positive payments require no open exposure or pending loss state. New PDAs use the rent sysvar at threshold 1.0 or 2.0. Pool initialization requires an explicit deposit window. **An unsupported state can block an exit.** Legacy accounts, permissionless terminal returns and on-chain TWAP auctions and burns are outside this prototype.

Run the following after building the Rust reference programs and fetching the Squads and Futarchy fixtures. The [insurance workflow](.github/workflows/verify.yml) runs these comparisons. [The base log](results/insurance-v16.txt) distinguishes 39 comparisons from 16 additional Lean-only rejections using edited fixtures.

```sh
python -Bs scripts/insurance_v16.py "$CARGO_TARGET_DIR/deploy" --setup --fresh --continuous
python -Bs scripts/insurance_loss.py "$CARGO_TARGET_DIR/deploy"
python -Bs scripts/insurance_custody.py "$CARGO_TARGET_DIR/deploy"
python -Bs scripts/twap_authorities.py "$CARGO_TARGET_DIR/deploy"
python -Bs scripts/twap_policy.py "$CARGO_TARGET_DIR/deploy"
python -Bs scripts/twap_book_init.py "$CARGO_TARGET_DIR/deploy"
```

## Genesis Vote

The [opcode table](dispatch/DecisionGov/GenesisVoteDispatch.lean) selects the seven instructions in the [Rust reference](port/genesis-vote.md). The Handler DSL defines account checks, reads, scalar computations and writes. [Shared code](dispatch/DecisionGov/GenesisCommon.lean) resolves duplicate account indices, derives PDAs and calls the DSL System helpers for rent, allocation and assignment.

| Tag | Rust function | Lean path | Independent signed cases | What the replay checks |
|---|---|---|---:|---|
| 0 | `init_config` | [initConfig](dispatch/DecisionGov/GenesisCreate.lean) | 31 | Bind the mint, distribution authority and pool, check the schedule and create the config PDA. |
| 2 | `register_proposal` | [registerProposal](dispatch/DecisionGov/GenesisCreate.lean) | 31 | Require the proposer, complete entries and full supply, then store the entry count and amount. |
| 3 | `vote`, `retract_legacy_vote` | [vote](dispatch/DecisionGov/GenesisBallot.lean) | 102 | Back, refresh or retract, check principal and nonce, update both tallies and invoke SetVoteLock. Legacy unlock preserves the historical layout. |
| 4 | `trigger` | [trigger](dispatch/DecisionGov/GenesisTrigger.lean) | 52 | Check the registered snapshot, schedule, strict quorum over live principal and strict majority over votes. Invoke Distribution to seal the winner. |
| 5, 6 | `assert_executed`, `assert_bootstrap_ended` | [assertions](dispatch/DecisionGov/GenesisVote.lean) | 98 | Check execution of this proposal or the inclusive end slot and the bound pool. |
| 7 | `retire_terminal_ballot` | [retireTerminalBallot](dispatch/DecisionGov/GenesisRetire.lean) | 59 | Require the pool signer, retire a live vote once, handle inactive ballots and permit refunds only after the fallback deadline. |

The [creation](dispatch/DecisionGov/GenesisCreateProofs.lean), [ballot](dispatch/DecisionGov/GenesisBallotProofs.lean) and [terminal](dispatch/DecisionGov/GenesisTerminalProofs.lean) proofs check the Handler update bounds and account access rules. The scalar proofs cover principal and 128-bit weight conservation, strict majority arithmetic, the execution interval and the refund gate. These proofs do not cover the external CPI implementations or the compiler.

The [Lean theorem](dispatch/DecisionGov/GenesisVoteProofs.lean) derives the corresponding condition for each successful opcode-table run under Agave bounds. It also proves unchanged account views and zero CPI calls. The outer guard checks the five config seeds, bump and proposal address. The variable-length PDA derivations, outer wrapper and compiled binary remain outside that theorem.

After building the Rust references above and the DSL programs below, run

```sh
python -Bs scripts/genesis_assertions.py "$CARGO_TARGET_DIR/deploy"
python -Bs scripts/genesis_lifecycle.py "$CARGO_TARGET_DIR/deploy"
python -Bs scripts/distribution_lifecycle.py "$CARGO_TARGET_DIR/deploy"
python -Bs scripts/genesis_lifecycle.py "$CARGO_TARGET_DIR/deploy" --lean-distribution build/Distribution.so
```

The [assertion replay](results/genesis-assertions.txt) covers 20 accepted and 78 rejected calls. The [lifecycle replay](results/genesis-lifecycle.txt) covers 275 isolated cases and 16 transactions across two continuous sequences, one sealed and one expired. Each pair uses the same signed transaction in isolated LiteSVM banks. The harness checks acceptance or rejection, account bytes and metadata, fees, rollback and the ordered CPI program IDs, instruction data and account lists. Error numbers, logs and compute usage can differ.

The default run changes only Genesis Vote. The [joint replay](results/genesis-distribution.txt) changes both Genesis Vote and Distribution. Both runs use Rust Subledger. The [standalone Distribution replay](results/distribution-lifecycle.txt) checks 208 transactions including 16 consecutive requests on one state. Isolated retirement cases use a test pool signer. Both sequences also invoke retirement from Rust Subledger with the canonical pool PDA. They start with a resolved, empty market and fully impaired insurance, so the terminal withdrawal pays zero. These sequences do not exercise a positive payout or establish equivalence for every input.

## Dispatch compatibility

The [history proof](GOVERNANCE.md) uses the same pinned checkout and cache. Add `--modules-only` to the Node command below to check the theorems without emitting binaries.

The dispatch job builds Genesis Vote alongside the governance producer and Incentives consumer for [Percolator Lean at 26b0e06](https://github.com/aeyakovenko/percolator-lean/tree/26b0e06d26e6dd5a732229a7dab22d486603645c). It uses that checkout's [LeanSVM at dea58df](https://github.com/aeyakovenko/lean-svm/tree/dea58dfc7b09bc3f39b1624c7b47a2e7fb626cc5). It retains the four-program regression profile at 8504f03 separately.

With both clean checkouts at the indicated revisions and the same external fixtures available, run

```sh
node scripts/incentives.cjs ../percolator-dispatch ../svm-dispatch --dispatch
python -Bs scripts/decision_dsl.py build/dispatch-profile/governance_module.so
python -Bs scripts/governance.py --dispatch build/dispatch-profile
python -Bs scripts/governance_scope.py build/dispatch-profile
```

| Program | Entry | SHA-256 |
|---|---|---|
| [Distribution](dispatch/DecisionGov/Distribution/Program.lean) | `DecisionGov.Distribution.dispatch` | `f9a688b53271e48ab48d8d60626b644b48d3411b4047bbc445435b8eab34e189` |
| [Genesis Vote](dispatch/DecisionGov/GenesisVoteDispatch.lean) | `DecisionGov.GenesisVote.combined` | `e4757a311e18933d1a95e7662c5874cd5c45c8c76bd057394010f7f0a3040de0` |
| [Typed producer](dispatch/Percolator/GovernanceModule.lean) | `Percolator.GovernanceModule.dispatch` | `da30ca8c5ac71c42b56bdca45c2a80e6b3bbb7bd4596f24271e0bd7788361d21` |
| Upstream consumer | `Percolator.Incentives.entry` | `c1397ca5a12c20f0c9e4d20a1bcaa9cb594a4979a4ce41258a5597d3675e8490` |

The build verifies the consumer against upstream's manifest. Both binaries are checked before the [decision and veto tests](INTEGRATION.md). The [build script](scripts/certify.lean) uses the same strict driver as [lean-svm build --certify](https://github.com/aeyakovenko/lean-svm/blob/dea58dfc7b09bc3f39b1624c7b47a2e7fb626cc5/Main.lean#L209-L230) for both programs, following [Percolator's build](https://github.com/aeyakovenko/percolator-lean/blob/26b0e06d26e6dd5a732229a7dab22d486603645c/scripts/build-and-test.sh#L55-L56). It checks translation, lowering, optimization and refinement and writes only the certified pre-peephole bytes. The [build report](results/governance-certification.txt) lists the separate read-bounds result for each program. We do not enable `--require-read-bounds` or generate a separate `--kernel-proof` artifact. The [pinned read-bounds checker](https://github.com/aeyakovenko/lean-svm/blob/dea58dfc7b09bc3f39b1624c7b47a2e7fb626cc5/LeanSVM/Compiler/DataLenBoundsCertify.lean#L1-L9) documents a limitation for writes through stack buffers. The adapter uses such a buffer for address derivation. A missing certificate leaves this property open. The [Lean promises](GOVERNANCE.md) cover source-level behavior. Compiler validation does not extend these promises to other entrypoints.

Genesis Vote, Distribution and the older four-program profile use their original emitters. These tests do not exercise the new revision's Core and Insurance programs or migrate coin-voting accounts.

## What still needs execution

[PoolExit](DecisionGov/PoolExit.lean), [ControllerWire](DecisionGov/ControllerWire.lean), [TwapCustody](DecisionGov/TwapCustody.lean) and [RewardWire](DecisionGov/RewardWire.lean) are pure models. They rely on caller-supplied account metadata, canonical PDA results, engine layout parameters or observed post-call balances. A projected write or transfer becomes valid only if the real program accepts the operation and all required calls succeed atomically. The next integration step is to exercise the remaining custody, redemption, settlement and rewards flows against the native programs with identical starting accounts.
