# Genesis with Percolator insurance receipts

A depositor can fund the insurance pool and vote on the allocation of 100% of
COIN. This mode puts the deposited quote at risk. A ballot counts the amount
deposited. The insurance receipt determines what the owner can take out.
No insurance principal goes into the spot pair.

## What ran

The [signed local test](results/insured-genesis.txt) starts with a fresh DEX,
market and insurance pool. Each voter signs a deposit into Genesis. Genesis
moves the quote into its transit account, signs as the GEN1 PDA and calls
Insurance. Insurance calls Core, which moves the tokens into the DEX vault
through SPL Token. A failed minimum-share check rolls back the ballot and the
transfer together. The receipt belongs to the PDA and is bound to one ballot.

Three participants deposit 40,000, 25,000 and 35,000 units of mock quote with
six decimals. The first two back the same plan. The third backs a different
one. The first deposit leaves 1,000 raw shares permanently locked in the pool.
With an initially empty pool at par those shares represent 0.001 quote.

| Simulated loss before trigger | Winner by nominal vote | Total paid back to owners | Cash backing locked shares | Cash moved into buffer |
| --- | --- | ---: | ---: | ---: |
| None | 65,000 to 35,000 | 99,999.999 | 0.001 | 0 |
| 20% | 65,000 to 35,000 | 79,999.9992 | 0.0008 | 20,000 |
| 100% | 65,000 to 35,000 | 0 | 0 | 100,000 |

All three winning runs pay the same one million COIN on the original mint.
For the losses, [the test harness](scripts/insurance_bank.py) directly
reclassifies insurance cash into the market buffer. The SPL balance stays
constant. No liquidation or trading loss is generated. Pricing, requests,
payouts and forfeitures still go through the compiled programs. Counting the
nominal vote even after a total loss is a design choice to review.

The fourth run ties at 25,000 each with a 20% loss. Neither plan seals.
After the trigger window the owners retract and receive 19,999.9992 and
20,000 respectively. Claims and burns fail. All COIN remains in custody
indefinitely under the current rules. There is no fallback administrator.

Only the first run proceeds into a [signed perps test](scripts/core_market.py).
Two depositors each post 100 units of recovered quote as collateral per trade.
They sign both the opening and the reduce-only close of five contracts per
side. With a starting price of 100 the initial margin is 50 and maintenance
is 25. A withdrawal that would leave one raw unit less than the required
initial margin fails with error 107 and leaves the accounts unchanged.

| Entry | Exit | Long withdrawal | Short withdrawal |
| ---: | ---: | ---: | ---: |
| 100 | 100 | 100 | 100 |
| 100 | 110 | 150 | 50 |
| 100 | 90 | 50 | 150 |

The test oracle moves by 0.5 every two slots while a trade is open. Two
rounds of portfolio refreshes collect losses and pay gains at each new price.
The test checks both portfolios, open interest, collateral and SPL balances
along the way. Each close leaves zero open interest. Across all three trades
the two opposite moves cancel out. The participants recover their original
balances and the insurance pool and COIN accounts stay unchanged. Trading
fees are zero in this fixture. Default and liquidation remain untested.

The same local bank then tests the [two MetaDAO markets](ESCROW.md) with
the v0.6.0 binaries. A [separate replay](DEVNET.md) uses a devnet snapshot
and stops after the first proposal fails.
A voluntary LP contributes claimed COIN and an independent quote asset.
The test checks that the insurance pool is unchanged after both markets.
There is no automatic spending of surplus or guarantee of starting liquidity.

## Withdrawal rules

- Retract any active vote first. A depositor redeems the entire receipt into
  their own quote account. A successful exit retires the full nominal weight
  even if fewer tokens come back. There is no fixed-price refund in this mode.
- Without a delay, the cash value is the integer floor of shares times current
  insurance cash divided by total pool shares. A withdrawal must meet the
  owner's positive minimum and any cooldown.
- With a delay, request the receipt first. The payout is capped by the request
  as well as current cash value. A three-slot test cancels, requests again,
  checks refusal one slot early and then withdraws. The [direct pool test](results/insurance-bank.txt)
  also verifies a top-up after the request cannot raise its cap.
- A voter can surrender a worthless receipt for zero only if Insurance accepts
  the forfeit. The wrapper requires a live, bound pool and market. Retirement
  after market removal, account cleanup and rent recovery through Genesis
  remain open.

## Instruction additions

The base instructions, clock and PDA seeds are in [ESCROW.md](ESCROW.md).
All amounts are little-endian u64. Each public key takes 32 bytes.

**Op 11** takes the seven accounts of op 0 and the same three timing fields,
followed by Insurance program, Core program, pool and market keys. The 384-byte
config stores these at offsets 256, 288, 320 and 352. The ballot is 160 bytes
and stores its receipt key at offset 128. Ops 4 and 5 reject this layout.
The signer chooses the deployment keys. Participants must verify them and
the pool terms before funding. Genesis checks the bindings at use time.

For ops 12–16 supply these 15 distinct accounts in order. A star means
writable. The voter always signs.

1. Config*, ballot*, voter, quote mint, transit vault*, GEN1 authority, SPL Token
2. Voter quote account*, Insurance program, Core program, insurance pool*
3. DEX*, market*, DEX vault*, receipt*

On first deposit provide a new, zeroed 128-byte account owned by Insurance.
It must sign that deposit. Use the same receipt on subsequent operations.

| Op | Payload after opcode | Effect |
| --- | --- | --- |
| 12 | Amount, minimum shares | Deposit or add to the receipt. Both fields must be positive. |
| 13 | Minimum quote | Withdraw all shares with a positive minimum. |
| 14 | Empty | Forfeit all worthless shares. |
| 15 | Empty | Request withdrawal of all shares. |
| 16 | Empty | Cancel a pending request. |

## Code and verification boundary

[Insured.lean](DecisionGov/Insured.lean) is the entrypoint for GenesisEscrow.
[Percolator Insurance](https://github.com/aeyakovenko/percolator-lean/tree/8504f03c9fceba94c1f2bf6dcb0d2b74b3236329/Percolator/Insurance/Impl)
builds to the 43,416-byte ELF listed in the pinned
[programs.json](https://github.com/aeyakovenko/percolator-lean/blob/8504f03c9fceba94c1f2bf6dcb0d2b74b3236329/programs.json).
The 244,976-byte [Core](https://github.com/aeyakovenko/percolator-lean/blob/8504f03c9fceba94c1f2bf6dcb0d2b74b3236329/Percolator/Core/Program.lean)
ELF contains all 23 entries in the same pinned dispatcher. Its SHA-256 is
`e3abc9852d6e4184e9deaf48ac1e851b7a0a1b28b842ab722f415bf541bd7558`.
[CoreInsurance.lean](scripts/CoreInsurance.lean) is retained for one baseline
comparison with the older four-instruction test. The main Genesis tests
require the full Core. The harness checks the hashes before loading any ELF.

[Receipt.lean](DecisionGov/Receipt.lean) models the pinned Lean share math.
[Insurance.lean](DecisionGov/Insurance.lean) separately models the
[Rust subledger](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/subledger/src/lib.rs)
in Lean, including virtual shares and principal caps. These rules differ.
Only the Percolator Lean program prices receipts in the signed test. The
[proofs](Proofs.lean) concern the models and assume authenticated inputs.
They do not certify the binaries, external programs or economic design.

## Reproduce

Use the [pinned toolchain](README.md) and a clean checkout. The first set
runs against the checked-in binaries without an RPC or wallet.

```sh
node scripts/test.mjs
python -m pip install solders==0.29.0
python -Bs scripts/fixtures.py --download
python -Bs scripts/insurance_bank.py
python -Bs scripts/core_market.py build/genesis-trace.json
python -Bs scripts/escrow_dao.py build/genesis-trace.json --insured
python -Bs scripts/verify.py --with-lean --with-percolator
```

The [native Core workflow](.github/workflows/rebuild-core.yml) uses the pinned
LeanSVM CLI with `--certify`. Its [first successful run](https://github.com/SrMessiSOL/percolator-meta-lean/actions/runs/52067750901)
spent about 27 minutes building the compiler and modules and 15 minutes
compiling and checking Core. These are observations on one GitHub runner.

For a local rebuild after the module tests, set up a separate, clean upstream
checkout. The following commands use the default LeanSVM path created by the
tests. The local driver uses `lean --run` and may take longer.

```sh
git clone https://github.com/aeyakovenko/percolator-lean.git ../upstream
git -C ../upstream checkout --detach 8504f03c9fceba94c1f2bf6dcb0d2b74b3236329
node scripts/compile.mjs --escrow
node scripts/incentives.cjs ../upstream .lake/packages/lean-svm --insurance
node scripts/incentives.cjs ../upstream .lake/packages/lean-svm --core
python -Bs scripts/verify.py --with-lean --with-percolator
```

The build compares Insurance and Core to the pinned upstream sizes and SHA-256.
The signed tests compare GenesisEscrow and CoreInsurance to the recorded
local hashes. Start from a clean build directory when changing source pins.
