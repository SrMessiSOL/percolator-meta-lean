# Distribution and the Genesis supply

**Genesis Vote requires the proposal to allocate the full COIN supply.** Distribution on its own lets the configured authority seal a nonempty partial allocation. Keeping both rules preserves the [Rust Distribution contract](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/distribution/src/lib.rs) and the stricter [Genesis Vote path](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/genesis-vote/src/lib.rs). These programs do not set an LP allocation or start a decision market.

## What to review

Start with the [six dispatch rows](dispatch/DecisionGov/Distribution/Program.lean). For each pair, read the promises alongside the Handler implementation. The last column describes the effect at the boundary the proof covers.

| Rust instruction | Who can act and when | Effect |
| --- | --- | --- |
| 0 `init_config` | The payer signs. The mint has fixed, nonzero supply and no freeze authority. Its vault under the config holds at least that supply. | The new record binds mint, vault, authority, positive window, supply and bump. It has no winner. |
| 1 `create_proposal` | Any creator signs before a winner is sealed, for 1–10,000 entries. | The header starts empty. The payer funds rent for the final size while the initial allocation stores only the header. [Creation promises](dispatch/DecisionGov/Distribution/Audit/Create.lean) · [handlers](dispatch/DecisionGov/Distribution/Impl/Create.lean) |
| 2 `append_entries` | The creator signs for an open proposal of this config. The decoded batch must fit the capacity and the sum must fit the supply. | Count and total advance without wrapping. The wire decoder accepts only nonzero keys and amounts. An empty batch keeps the totals. |
| 3 `seal_winner` | The configured authority signs, no winner exists, the proposal belongs to this config and has entries, and the total is at most supply. | Record the winner, slot and sealed flag. [Allocation promises](dispatch/DecisionGov/Distribution/Audit/Allocation.lean) · [handlers](dispatch/DecisionGov/Distribution/Impl/Allocation.lean) |
| 4 `claim` | Before expiry the named recipient signs for a nonzero winning entry. The initialized SPL destination has that owner and mint. | Request the whole amount. Clear that entry's amount only. Another entry for the same key remains claimable. |
| 5 `burn_unclaimed` | Any signer at or after the saturating deadline can request a burn. | Request the actual vault balance. Skip the SPL call when empty. [Payout promises](dispatch/DecisionGov/Distribution/Audit/Payout.lean) · [handlers](dispatch/DecisionGov/Distribution/Impl/Payout.lean) |

### What binds the vote

The [cross-program promises](dispatch/DecisionGov/Distribution/Audit/Genesis.lean) and [proofs](dispatch/DecisionGov/Distribution/Proofs/Genesis.lean) follow the real registration and trigger reads. Registration requires a filled proposal and an amount equal to supply. The registration write encodes both keys, the count and the amount, including the unaligned fields at bytes 97 and 101. Trigger compares that snapshot with the proposal. The composition assumes those four fields are preserved during voting. It does not authenticate an individual recipient list by hash or prove the entire transaction history.

The [retention proofs](dispatch/DecisionGov/Distribution/Proofs/Retention.lean) establish that a successful read followed by the proposal write of `castBallot` or `retireLive` preserves the four fields in a 112-byte record. This includes refreshing and retracting a ballot. These handlers may change tallies and clear the three padding bytes at the end.

### Verification boundary

- The creation proofs cover guarded reads, computation, fixed writes and bounded rent arithmetic. Allocation proves signer binding, conditions on decoded inputs, natural-number totals and seal fields. Payout proves timing, necessary account bindings, requested amounts and the selected amount write.
- The [proof build](dispatch/DecisionGov/Distribution/Proofs/All.lean) checks transitive axioms. The [source count](results/distribution-surface.txt) includes complete local implementation and promise files, comments and shared imports. It breaks out the extra Genesis dependencies and counts proofs separately. Lean and lean-svm are upstream dependencies.
- Packet parsing, dynamic copying and resizing, PDA syscalls, System and SPL effects, rollback and the emitted program still require runtime checks. The build uses the ordinary lean-svm compiler. There is no `--certify` result for this binary.
- Append limits each batch to 10,240 bytes of entry data. This guard gives the compiler a bound for the memory copy and does not cap the size of the complete proposal. The DSL checks nonzero lamports on program-owned accounts. Rust can perform an ownership check without that extra predicate. Validation order and numeric errors can differ. The finite replays check acceptance, account state and the inner calls specified by each harness.

## Reproduce

Use the pins and Rust build steps in [RUNTIME.md](RUNTIME.md) and the [dispatch job](.github/workflows/verify.yml). From the repository root with those checkouts and Rust programs available, run

```sh
node scripts/incentives.cjs build/percolator-dispatch build/svm-dispatch --dispatch
python -Bs scripts/audit_surface.py --check
python -Bs scripts/distribution_lifecycle.py build/rust-elf
python -Bs scripts/genesis_lifecycle.py build/rust-elf --lean-distribution build/Distribution.so
```

The [standalone run](results/distribution-lifecycle.txt) compares Distribution against Rust, including a sequence without resetting accounts. The [joint run](results/genesis-distribution.txt) replaces both Genesis Vote and Distribution in the Lean bank and keeps the same Rust Subledger in both banks. It reuses the [Genesis Vote cases](results/genesis-lifecycle.txt) and counts as an additional configuration of the same cases.
