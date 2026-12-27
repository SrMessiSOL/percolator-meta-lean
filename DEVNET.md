# What changed in the devnet replay

**Solana devnet was read only.** The harness saved three public program
payloads at finalized slot 537562629. It executed signed transactions in
LiteSVM with disposable accounts. No deployment, airdrop, wallet or on-chain
test transaction was involved.

The first proposal asks Squads to deposit liquidity under DAO control.
The same eight swaps produce different outcomes in the two local runs.

| First decision | Pinned MetaDAO v0.6.0 | Recorded devnet programs |
| --- | ---: | ---: |
| Starting spot pair | 100,000 COIN / 10,000 mock USDC | 100,000 COIN / 10,000 mock USDC |
| Duration | 1 day | 10 days |
| TWAP start delay | 0 | 1 day |
| Weight for elapsed time | New observation | Previous observation |
| Required PASS premium | 3% | 10% |
| PASS TWAP, raw | 105,488,825,162 | 104,430,625,559 |
| FAIL TWAP, raw | 102,250,162,663 | 101,936,222,580 |
| Observed premium | 3.1674% | 2.4470% |
| Futarchy outcome | Passed | Failed |
| Control of the LP afterward | DAO vault after the signed gift | Original provider |

The same local trade amounts and ordering are spaced over each proposal's
own duration. The settlement test calculates the integer threshold from the
FAIL TWAP and requires a strict excess. The observed prices also changed.
The two runs therefore cannot isolate the effect of the threshold alone.

In the [first run](results/insured-genesis.txt), the provider separately signs
the donation and Squads executes the deposit. The second market then uses
the DAO's position. In the [snapshot replay](results/devnet-replay.txt),
Futarchy votes against the first proposal. Squads refuses execution and the
provider keeps the LP. There is no second market. The COIN mint and insurance
balances remain unchanged through the decision.

## Limits

- The [recorded hashes and deployment addresses](results/devnet-snapshot.json)
  identify the exact Futarchy, Squads and Conditional Vault program accounts.
  Each differs from the older fixture even after allowing for zero padding.
  The RPC check also verifies the Token and Associated Token program loaders
  and the Squads global config address, owner and discriminator.
- The local tests supply mock quote tokens, a clock, a Squads configuration
  and a fee treasury. DAO creation checks the two original members. To queue
  transactions, the local harness then substitutes a disposable signer for
  the Initiate/Execute member. The DAO remains the sole voter. This does
  not establish access to a live executor or permission to launch a live DAO.
- The separate Squads adapter check uses a synthetic approved proposal.
  The new-DAO decision tests concern liquidity. They do not prove the
  incentive adapter accepts a new typed proposal layout in a live deployment.
- No addresses are assumed for GenesisEscrow, DecisionGov, Percolator Core
  or Insurance on devnet. This version uses a reduced Core dispatcher
  and the original Insurance binary locally.

## Compatibility details

The older InitializeDao payload returns Anchor error 102 with the recorded
Futarchy program. [The newer initializer](scripts/devnet_dao.py) appends a
signed 16-bit threshold and a team key. In this fixture both thresholds are
300 bps and the creator is the team. The new DAO enables typed proposals.
For the tested ExecuteArbitrary action the proposal stores its own duration
and 1,000 bps threshold. The replay reads those fields on launch.

The newer proposal requires the multisig and its vault transaction in the
initialization accounts. Launch checks the active Squads proposal and the
corresponding transaction again. The newer oracle weights the previous
observation for the time elapsed after the start delay. Each swap is checked
against independent arithmetic using the pre-swap reserves.

Relevant source material includes the
[versioned interfaces](https://github.com/metaDAOproject/programs/tree/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/sdk/src/futarchy/v0.6/types),
[proposal terms](https://github.com/metaDAOproject/programs/blob/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/programs/futarchy/src/state/proposal_action.rs)
and [TWAP update](https://github.com/metaDAOproject/programs/blob/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/programs/futarchy/src/state/futarchy_amm.rs).
A successful replay establishes compatibility with the sampled bytes. It
does not identify the exact source revision of a deployed program.

## Reproduce

Start from a clean checkout with the dependencies in [README.md](README.md).
The preflight uses public read-only RPC methods. It writes the three program
payloads only when explicitly requested. The destination must be new.

```sh
node scripts/test.mjs
python -Bs scripts/fixtures.py --download
python -Bs scripts/devnet_preflight.py --save-fixtures build/devnet
```

The preflight returns 0 for a match to the old fixtures, 1 for differences and
2 for a failed request or invalid setup. The recorded comparison returns 1.
Review the three differences and the loader and config checks. Use the
following commands for local verification with a complete snapshot.

```sh
python -Bs scripts/devnet_checks.py
python -Bs scripts/escrow_dao.py build/genesis-trace.json --insured --devnet-snapshot
```

The replay requires the recorded program IDs, deployment slots, sizes and
digests. A new deployment requires review before repeating the comparison.
The binaries from devnet stay out of Git. Standard CI runs offline checks
for loader identity and the two oracle calculations, plus the full signed
v0.6.0 path. To include a saved snapshot in the complete local run, use
`python -Bs scripts/verify.py --with-lean --with-percolator --with-devnet-snapshot`.
