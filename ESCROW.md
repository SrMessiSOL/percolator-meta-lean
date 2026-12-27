# Genesis on Solana

[Insured.lean](DecisionGov/Insured.lean) extends the election in
[Escrow.lean](DecisionGov/Escrow.lean). Together they compile to one sBPF v3 program for the
local experiment. It accepts real SPL deposits in LiteSVM, calculates both
strict majorities, seals a complete allocation, pays claims and burns expired
amounts. The custody authority is a program-derived address (PDA). There is
no administrator instruction for choosing a winner or transferring COIN.

**Funding modes.** The instruction table below describes refundable deposits
(op 0). A voter can recover unlocked nominal principal. The [insurance mode](INSURANCE.md)
(op 11) binds a second layout to Percolator and exposes deposits to losses.
Both modes share the voting, claim and expiry rules.
The program only records liquidity terms. Neither a vote nor a claim spends
the provider's wallet. Providing liquidity and giving the position to the DAO
require separate signed actions. No public deployment or wallet is configured.

## Reproduce

Use the repository toolchain described in [README.md](README.md). These
checks need no Solana RPC or funded wallet. Network access is used only to
download dependencies and the pinned test programs.

```sh
node scripts/test.mjs
python -m pip install solders==0.29.0
python -Bs scripts/fixtures.py --download
python -Bs scripts/escrow_dao.py build/genesis-trace.json
python -Bs scripts/escrow_dao.py build/genesis-trace.json --insured
python -Bs scripts/verify.py --with-lean --with-percolator
```

The test suite compiles the Lean modules, checks proofs and exercises the
committed ELF against its [SHA-256](results/escrow.sha256). To regenerate the
binary, run `node scripts/compile.mjs --escrow` after the module build. Both
Node commands also accept the same local checkout of the pinned LeanSVM
revision. The first compiler build can take substantially longer than the
tests. Use a clean checkout for reproduction. The LeanSVM compiler runs its
standard validation gates. There is no formal proof of equivalence between
the released ELF and the pure election specification.

## Recorded run

The [34,992-byte ELF](build/GenesisEscrow.so) has 4,332 instructions and a
240-byte maximum stack frame reported by the compiler. The [refundable test](results/escrow-and-dao.txt)
executes two elections from the Lean trace. One expires with 850,000 paid
and 150,000 burned. The other pays all 1,000,000 COIN. A separate
[tie test](results/escrow-tie.txt) rejects both plans and a late trigger after
one voter leaves. All voting quote returns to the voters in these scenarios.

The all-claimed run uses the same bank and COIN mint for two decision
markets. The first provider owns the initial LP. The controller checks the
winning terms against that recipient's claim before using the fixture.
The MetaDAO quote mint is separate from the voting deposit mint.

1. A provider contributes 100,000 COIN and 10,000 mock USDC. Another recipient stakes 100 COIN. Signed instructions initialize the question, vaults and outcome mints. Eight swaps drive the first time-weighted prices and Futarchy approves the Squads proposal.
2. Trading changes the redeemable amounts to 94,500.132219 COIN and 10,598.5 mock USDC. To restore the original pair, the provider contributes another 5,499.867781 COIN from their allocation and keeps 598.5 mock USDC. The provider signs the withdrawal and donation. Squads signs the redeposit by CPI. These steps settle in one transaction. A test one raw quote unit short rolls everything back.
3. The second decision market launches with the Squads vault as owner. Squads refuses a withdrawal before approval. Another eight swaps produce the second vote and Squads then redeems into the treasury. The final spot reserves are empty.

| Final balance after the second redemption | COIN | Mock USDC |
| --- | ---: | ---: |
| Squads treasury | 94,500.132219 | 10,598.5 |
| Protocol fees | 73.080252 | 3 |
| Original LP | 44,500.132219 | 598.5 |
| Both traders combined | 10,926.655310 | 800 |
| First recipient including 100 staked | 600,000 | 0 |
| Second recipient | 250,000 | 0 |
| **Total** | **1,000,000** | **12,000** |

The local quote includes 1,000 mock USDC issued to each trader. The test
uses a simulated clock, a synthetic global Squads configuration and a
disposable key in place of the configured Initiate/Execute member. The DAO
remains the sole voting member. Program instructions update the price
observations. The command in this document selects the signed-trades path.
The standalone DAO fixture also retains a simpler synthetic-price mode.

The test demonstrates a **voluntary transfer after the first decision**.
The provider can decline it. Direct ownership by a new DAO before it can
approve its first transaction remains a separate bootstrap problem. The
amounts are specific to this trading sequence. The first proposal cannot
guarantee sufficient liquidity or force the provider to cover a shortfall.

## How participants choose

A creator signs a roster of recipients and amounts together with its proposed
liquidity terms. Depositors back a completed proposal with their entire current
balance. An increase to the deposit immediately increases the denominator.
Its added weight becomes active upon refresh. A voter must retract before
switching proposals or withdrawing. Any caller can trigger a qualifying
proposal during the trigger interval.

Both majority checks use integer division to avoid doubling a u64. Turnout
must exceed half the outstanding principal. Support for the proposed winner
must exceed half the principal voted. The program reads both totals when
triggered. An exact tie cannot win. Missing the trigger window leaves the
COIN vault unsealed. Claims and burns then remain disabled. A voter can
still retract and withdraw at the value allowed by the funding mode.
This experiment has no unsealed
COIN recovery instruction.

The [pure strategy model](DecisionGov/Strategy.lean) checks three options.

| Choice | Source of COIN | Eligible quote in the model |
| --- | --- | --- |
| No LP | No allocation required for liquidity | None |
| Voluntary | Provider's received allocation | Voluntary funds already received |
| DAO-owned | DAO vault's received allocation | Voluntary funds and settled, unencumbered surplus |

The model can wait for the reserve floor or permit an initial spot-only
deposit. An independent check of actual reserves, ownership and proposal
stake still precedes opening decision markets. The caller must authenticate
receipt identities, custody and source of funds. There is no automatic
conversion of insurance principal or unrealized surplus to quote liquidity.
The richer lot, price and receipt policies in this model run off-chain.

## Account and instruction reference

All quantities are unsigned little-endian u64 base units unless marked as
keys (32 bytes) or opcodes (one byte). Keys are distinct within an instruction.
The config and proposal are fresh program-owned accounts preallocated via the
System Program. Both must sign their own initialization. Allocate the config
with 256 bytes and each proposal with 176 + 48 × capacity bytes. Rent funding
for the ballot PDA precedes instruction 3. The program allocates and assigns
that PDA itself.

The vault authority derives from `[b"GEN1", config]`. The ballot derives
from `[b"BAL1", config, voter]`. Use the current program ID and the canonical
bump. Both vaults use the original SPL Token program, standard non-native
accounts and the same PDA authority. Vaults cannot have delegates or close
authorities. The COIN and quote mint must differ. COIN has no freeze or mint
authority. The full initial COIN supply must be in its vault at initialization.
The quote vault must be empty. The experiment uses a local mock quote asset.

In the table, **w** requires a writable account and **s** requires a signer.
The token program is the original SPL Token program. Each payload follows
its opcode without padding.

| Op | Payload | Ordered accounts |
| --- | --- | --- |
| 0 Init | W, D, claim duration | config ws, COIN mint, COIN vault, authority, quote mint, quote vault, token |
| 1 Propose | capacity, mode, provider key, provider index, planned COIN, quote floor, policy | config, proposal ws, creator s |
| 2 Append | recipient key, quantity | config, proposal w, creator s |
| 3 Open ballot | empty | config, ballot w, voter s, System Program |
| 4 Deposit | quantity | config w, ballot w, voter s, quote mint, quote vault w, authority, token, voter token account w |
| 5 Withdraw | quantity | same as deposit |
| 6 Back | nonce, expected principal | config w, ballot w, voter s, proposal w |
| 7 Retract | nonce | same as back |
| 8 Trigger | empty | config w, proposal |
| 9 Claim | zero-based entry index | config w, proposal w, recipient s, COIN mint, COIN vault w, authority, token, recipient COIN account w |
| 10 Expire | empty | config w, COIN mint w, COIN vault w, authority, token |

Mode 0 means no LP and requires all remaining terms to be zero. Mode 1 means
voluntary and mode 2 records DAO ownership as the intended outcome. For both
funded modes, the selected entry must match the nominated provider and cover
the planned COIN. Policy 0 means wait, 1 means spot-only if short. A mode flag
alone cannot prove the nominated key belongs to a DAO. The separate Squads
test checks control by executing the position withdrawal.

Entries are strictly ordered by the tuple of four little-endian u64 words of
the public key. Each amount must be positive. Filling the final slot requires
the amount total to equal the complete supply. Proposals with open slots
cannot receive votes. There are 1 to 10,000 entries. The demo exercises small
plans and does not benchmark large submissions. No account close or rent
recovery instruction is implemented.

| Account | Offsets in bytes |
| --- | --- |
| Config | 0 tag, 8 phase, 16 COIN mint, 48 COIN vault, 80 quote mint, 112 quote vault, 144 supply, 152 deposit end, 160 voting end, 168 trigger end, 176 claim duration, 184 voted, 192 principal, 200 winner key, 232 deadline, 240 paid, 248 burned |
| Proposal | 0 tag, 8 config, 40 creator, 72 capacity, 80 count, 88 quantity sum, 96 support, 104 mode, 112 provider, 144 index, 152 planned COIN, 160 quote floor, 168 policy, 176 entries of 48 bytes each (key, amount, claimed flag) |
| Ballot | 0 tag, 8 config, 40 voter, 72 principal, 80 active weight, 88 nonce, 96 proposal key (ignored at zero weight) |

The clock slot at initialization is S. W is positive and at most D. Deposits
close at S + W. Backing closes at S + D. Triggering is available for the next
W slots. The trigger sets an exclusive claim deadline by saturating addition.
Expiry burns exactly the unclaimed amount. Tokens sent back to a vault by an
unrelated transfer do not increase an entitlement or recorded principal and
are outside the recovery model. The config phases are 0 open, 1 sealed and
2 closed. A missed trigger remains in phase 0 with its time window exhausted.
