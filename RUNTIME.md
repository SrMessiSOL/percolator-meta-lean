# Signed runtime tests

The [Rust inventory](PORTING.md) counts functions. This page counts the eight original instruction handlers exercised in three separately compiled programs. A local bank supplies initialized accounts, simulated time and disposable keys. The transactions use signature verification. None of these binaries is a complete substitute for its Rust program. No deployment, RPC or user funds are needed.

| Program | Original tag | Test evidence |
|---|---|---|
| Subledger | 6 | Both signers must authorize a position lock change. The test compares the entire account after success and after rejection. |
| Subledger | 10, 11 | A pool with no remaining owner claims and a principal-backed pool have separate predicates. The program checks the canonical key and bump for all seven seed schemes. |
| TWAP | 2 | The auction share plus savings cannot exceed 10,000 bps. Reconfiguration clears the auction split carry and keeps the other two digits. |
| TWAP | 4 | After the initial floor is set, only unchanged or higher values are accepted. Returning to the unset sentinel fails. |
| TWAP | 6, 12 | The book must belong to this config. A zero reserve denominator and a bid fee increase are rejected. |
| Market Controller | 1 | The controller validates the retirement address and signs the nested instruction with its PDA. The callee receives the market signer and collateral mint. |

## Evidence and limits

- [Subledger](results/subledger-sbf.txt) covers 225 principal assertions and 40 lock cases. A 96-byte legacy position accepts the instruction and cannot retain a vote lock. The 104-byte and current formats store the bit. Signers in this fixture are test keypairs. The Genesis Vote program is not the caller in this test.
- [TWAP](results/twap-sbf.txt) runs a signed eight-swap history in each of two separate MetaDAO v0.6.0 banks. Approval allows Squads to set the floor. A negative vote leaves the original floor unchanged. Another 53 proposals use an independent one-member test multisig. These test the four setters and replay protection, not a real DAO's voting or timelock policy.
- [Controller](results/market-sbf.txt) uses [InitProbe](DecisionGov/InitProbeProgram.lean) in place of a v16 engine. The probe records the received keys and body in its own account. One case deliberately fails after writing so that the test can verify rollback. The probe is test-only. The Lean Core trading experiments use a separate program and account format.

All three programs support a subset of the original wire format. The tests compare observable state and acceptance or rejection, without assuming exact Solana error numbers. Unsupported tags are rejected. Some account alias combinations are deliberately outside the implemented subset.

## Reproduce with the original compiler

Install the versions pinned in [Verify](.github/workflows/verify.yml). From the repository root in a POSIX shell run

```sh
node scripts/test.mjs
node scripts/compile.mjs
export LEAN_PATH="$PWD/build/test"
for target in subledger twap market initprobe; do
  lean -DwarningAsError=true --run scripts/emit-meta.lean "$target"
done
python -Bs scripts/fixtures.py --download
python -Bs scripts/subledger_sbf.py
python -Bs scripts/twap_sbf.py
python -Bs scripts/market_sbf.py
```

The Python harness checks outcomes and account bytes. Compute units can vary with temporary keys and PDA derivations. The workflow checks the generated ELF files against the committed binaries.

## Dispatch compatibility

The second job builds only the governance producer and Incentives consumer for [Percolator Lean at f13fe87](https://github.com/aeyakovenko/percolator-lean/tree/f13fe87c8ec181dae717e2c262d80cbbc3b2a324). It uses that checkout's [LeanSVM at dea58df](https://github.com/aeyakovenko/lean-svm/tree/dea58dfc7b09bc3f39b1624c7b47a2e7fb626cc5). It retains the four-program regression profile at 8504f03 separately.

With both clean checkouts at the indicated revisions and the same external fixtures available, run

```sh
node scripts/incentives.cjs ../percolator-dispatch ../svm-dispatch --dispatch
python -Bs scripts/governance.py --dispatch build/dispatch-profile
```

| Program | Entry | SHA-256 |
|---|---|---|
| Local producer | `Percolator.GovernanceModule.dispatch` | `f207796b25170c64d6abce56cc42653cc1050d746bfae73d02d9ef36440452df` |
| Upstream consumer | `Percolator.Incentives.entry` | `c1397ca5a12c20f0c9e4d20a1bcaa9cb594a4979a4ce41258a5597d3675e8490` |

The build verifies the consumer against upstream's manifest. Both binaries are checked before the [decision and veto tests](INTEGRATION.md). The producer uses standard LeanSVM compilation. The comparison emitter does not generate a kernel certificate. These tests do not exercise the new revision's Core and Insurance programs or migrate coin-voting accounts.

## What still needs execution

[PoolExit](DecisionGov/PoolExit.lean), [ControllerWire](DecisionGov/ControllerWire.lean), [TwapCustody](DecisionGov/TwapCustody.lean) and [RewardWire](DecisionGov/RewardWire.lean) are pure models. They rely on caller-supplied account metadata, canonical PDA results, engine layout parameters or observed post-call balances. A projected write or transfer becomes valid only if the real program accepts the operation and all required calls succeed atomically. The next integration step is to exercise the remaining custody, redemption, settlement and rewards flows against the native programs with identical starting accounts.
