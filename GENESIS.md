# Genesis and COIN distribution

This page documents the pure election specification and the original isolated SPL replay. [GenesisEscrow](ESCROW.md) implements the compiled path with PDA custody. It offers refundable deposits or [Percolator insurance receipts](INSURANCE.md). The [signed insurance run](results/insured-genesis.txt) follows the same COIN mint through DAO-owned liquidity.

How does a new DAO decide who receives COIN before it has a liquid market?
In this model the insurance pool's participants choose a complete allocation
by backing a proposal with nominal principal. A separate process funds spot
and decision markets. No one needs to trade COIN to cast a Genesis ballot.

## One election

The model takes a fixed COIN supply in base units, a start slot S, deposit
window W, delay D and claim duration C. All amounts are integers. It requires
0 < W ≤ D, positive supply and claim duration, and checked election dates.
E is S + D.

| Operation | Window | Effect |
| --- | --- | --- |
| Deposit | [S, S + W) | Add nominal insurance principal to the live denominator. |
| Register and back | [S, E) | Propose a full plan and back one proposal at a time. |
| Trigger | [E, E + W) | Anyone can seal a qualifying plan once, using live totals. |
| Claim | [seal, deadline) | Each recipient can pull their allocation to their own COIN account once. |
| Expire | From deadline | Finalize and burn all unclaimed COIN. |
| Unsealed terminal retirement | From E + W | On a resolved empty market, retire nominal principal and any live ballot. |

One vote represents one atom of nominal principal. Topping up increases
outstanding principal immediately. A ballot keeps its old weight until the
owner refreshes it. Refreshing replaces the weight. Switching proposals
requires retracting the old ballot. Both operations advance a per-owner
nonce. A retraction can change the result until a trigger succeeds.

A proposal must allocate **exactly the fixed supply** in 1 to 10,000 positive
entries. The creator signs the complete plan. It becomes immutable on
registration. The two independent strict tests at trigger are

```text
2 × voted principal > live outstanding principal
2 × support for this plan > voted principal
```

For example, if 70 out of 100 vote, a proposal with 40 wins against 30.
If only 50 vote, even unanimous support fails the first test. A 35 to 35
tie fails the second. No winner means no authorized COIN claims or burn.
A sealed plan survives later ballot retractions. The claim deadline uses
saturating addition of C to the seal slot.

## If no plan wins

A tie, insufficient participation or failure to trigger in time leaves the
award unset. Once the window closes, no later action in that election can
seal a plan, distribute tokens or start an expiry burn. The COIN stays in
the vault. A voter can retract and exit subject to the selected funding
mode. In insurance mode the receipt value can be zero.

[NoWinner.lean](DecisionGov/NoWinner.lean) proves this for arbitrary finite
histories with a nondecreasing clock, including rejected actions. It assumes
the same election and that claims and burns go through its award.
[NoWinnerTests.lean](NoWinnerTests.lean) includes boundary examples.
The rules follow the [Genesis reference](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/README.md#L205-L226).
The model provides no restart, discretionary transfer or recovery key.

## Reproduce the example

Run from the repository root with Lean 4.36.0, Node 22+, Git and an isolated
Python 3.13 environment. The first command fetches the pinned LeanSVM source
unless supplied an existing clean checkout.

```sh
node scripts/test.mjs
python -m pip install solders==0.29.0
python -Bs scripts/distribution_spl.py build/genesis-trace.json
```

The first command builds the model, checks 105 election and distribution
cases and 67 strategy cases, reports theorem dependencies and generates a [trace](results/genesis-trace.json).
The [demo](GenesisElectionDemo.lean) has three depositors, two proposals and
a winning vote of 65,000 to 35,000. It separates the depositors from the
recipients. The winning plan assigns 600,000, 250,000 and 150,000 COIN to
three example keys. There is no protocol percentage for LPs, founders or
depositors. Any allocation passing validation and the vote can win.

| Claims | Paid COIN | Burned COIN | Escrow after expiry |
| --- | ---: | ---: | ---: |
| Recipients 1 and 2 | 850,000 | 150,000 | 0 |
| All three | 1,000,000 | 0 | 0 |

Each replay creates a fresh SPL mint with six decimals and no freeze authority,
mints the entire supply to escrow, revokes mint authority, checks that a further
issuance fails, and verifies balances after every signed transfer and burn.
The [SPL replay](results/distribution-spl.txt) intentionally checks the exact
fixture. Eligibility, signer matching and time are modeled in Lean. An
ephemeral key signs for escrow in this isolated replay only. The compiled
path exercises a config-bound PDA, account and clock checks, persistent
claims and token CPIs on the actual sBPF program in LiteSVM.

## What pays for liquidity?

A winning allocation can include an LP. It cannot create the quote side.
In the example only the third recipient's **claimed** balance counts for the
LP. The conservative preflight assumes a verified DAO vault and a separate
proposal stake. Zero USDC cannot seed spot. At the illustrative price, 3,000
USDC can fund spot alone. A further 7,000 USDC actually received brings the
deposit to the example decision-market floor. The [first-deposit model](DecisionGov/Genesis.lean)
excludes insurance principal, encumbered funds, unrealized surplus and pledges.
The election imposes no universal liquidity threshold on a perpetuals market.

### DAO-owned liquidity for new Genesis markets

The winning Genesis proposal sets the COIN contribution, the liquidity
target and what to do if funding falls short. The DAO owns the LP position
from inception. Existing MetaDAO configurations keep their own governance.

The market first covers its obligations and the funding required by its
insurance pool. Only newly settled, spendable surplus can fund the quote
side. Insurance principal stays in the pool. When the accounting input
already reports net surplus, these costs have already been deducted.

The [Lean model](DecisionGov/Strategy.lean) calls this split `allocateNetSurplus`.
Until the target is met, all net surplus goes toward the remaining gap.
If a receipt exceeds that gap, only the amount needed to finish funding goes
to the LP. Futarchy decides how to use the remainder and subsequent surplus.
The [custody program](GENESIS_LP.md) enables payments only after it observes
both voted amounts in the decision market. Having enough funds in the
treasury leaves the DAO in the funding phase. Each payment needs its own
approved order after the handoff.

For later decisions Genesis also elects a minimum percentage of COIN supply
by choosing a book with an immutable threshold. The DAO funds one proposal
at a time with the actual pair returned by Hermit. Participants can combine
COIN in the same support campaign. Their COIN stays separate from the LP
and is locked from the successful launch until resolution. The
[accounting adapter](GENESIS_LP.md#net-settlement-from-percolator-core)
claims only the net amount signed by Core's reward recipient. No automatic
liability or insurance calculation is inferred from the fee counter.

This is the funding policy for the new DAO design. The signed
[Hermit replay](INTEGRATION.md#a-genesis-dao-with-a-native-decision-market)
uses example balances and test keys. Its reserve amounts are illustrative.
The new program has a separate build profile. The replay does not exercise it.

## Voluntary liquidity with the original COIN mint

The [linked LiteSVM test](scripts/genesis_handoff.py) uses the same bank,
fixed mint and recipient balances for the entire path within each scenario.
It tests a voluntary provider. The earlier DAO-controlled LP preflight is
a different ownership assumption.

```sh
python -Bs scripts/fixtures.py --download
python -Bs scripts/genesis_handoff.py build/genesis-trace.json
python -Bs scripts/verify.py --with-lean --with-percolator
```

- If the third recipient misses the claim, the 150,000 COIN expire. The first LP deposit fails atomically. The DAO has no spot reserves and the provider retains the full 10,000 simulated USDC.
- If all recipients claim, the third supplies 100,000 of their 150,000 COIN and 10,000 simulated USDC. The provider owns the LP position. The first recipient separately stakes 100 COIN. MetaDAO opens the proposal with 50,000 COIN and 5,000 USDC in each conditional reserve. These complementary outcomes share backing.
- The [recorded run](results/genesis-handoff.txt) accounts for every COIN on the original mint. No additional issuance or insurance transfer funds this path. The test uses a synthetic Squads configuration, active proposal and conditional vault fixtures. Escrow authority is temporary. This does not establish a live DAO's ability to control a position or generate surplus.

## Scope and references

- [Election.lean](DecisionGov/Election.lean) models one authenticated pool, one clock and one COIN vault. [Distribution.lean](DecisionGov/Distribution.lean) models the sealed allocation. Successful transitions return a new state. A refusal returns no state change. [Proofs](results/proofs.txt) include vote bounds, exclusivity of a strict majority, immutable award terms, no repeated claim and closed-supply accounting.
- The caller supplies authenticated identities and successful pool operations. A position retirement records nominal principal removed. Actual share pricing, losses and the amount payable to the owner are outside this model. No refund amount is guaranteed.
- This model requires one entry per recipient, with amounts consolidated before the vote. The upstream distributor can use multiple indices for one recipient. Here a proposal is a complete immutable list, registration closes at E and there are no legacy ballot encodings. This is a focused specification without a binary-compatible account implementation.
- Pinned upstream source at [d1a147cc](https://github.com/aeyakovenko/percolator-meta/tree/d1a147cc36d3302fc2115d77a8adae7b4fa87241) covers [registration and voting](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/genesis-vote/src/lib.rs#L813-L1271), [trigger](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/genesis-vote/src/lib.rs#L1301-L1418), [claims and burns](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/distribution/src/lib.rs#L640-L813) and [terminal retirement](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs#L2453-L2614).
