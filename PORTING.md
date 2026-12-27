# Rust to Lean function inventory

Reference [aeyakovenko/percolator-meta at `d1a147cc36d3`](https://github.com/aeyakovenko/percolator-meta/tree/d1a147cc36d3302fc2115d77a8adae7b4fa87241).
The 431 functions outside tests include private helpers, methods, nested functions and declarations. The [separate list](port/tests.tsv) contains 1,021 functions in tests, including helpers. The parser reads tracked Rust sources before macro expansion. It separates test directories, `#[test]` and `#[cfg(test)]` subtrees. It does not evaluate feature flags.

Each crate links to a row for every function with its original source and a Lean counterpart where available. Rows measure different kinds of evidence. Adding them together would overstate functional parity.

- **Compared** means the [differential runner](scripts/differential.py) executes the pinned Rust function and checks the Lean result on finite inputs. The [output](results/differential.txt) counts rows, not proofs. The harness supplies type aliases, constants, a minimal error type and stand-ins for keys, account metadata and instructions. Private helpers count when exercised through the compared operations. Address fixtures use Solana derivations indexed by the program and ordered seeds. Checks compare success or rejection and returned values. The accounting reader cases additionally match read error categories. This does not establish equivalence for all inputs.
- **Model** maps to a Lean calculation, codec, state transition or instruction plan. Runtime facts such as address derivation may come from the caller. These mappings still need cross-checks against Rust.
- **Part** covers a subset of the function. See the crate notes for missing account checks, side effects or runtime integration.
- **Alternate** uses a different account format or lifecycle for a related operation.
- **Missing** has no reviewed counterpart in this inventory.

| Crate | Source functions | Compared | Model | Part | Alternate | Missing |
|---|---:|---:|---:|---:|---:|---:|
| [distribution](port/distribution.md) | 22 | 10 | 0 | 12 | 0 | 0 |
| [genesis-vote](port/genesis-vote.md) | 27 | 16 | 0 | 11 | 0 | 0 |
| [market-controller](port/market-controller.md) | 39 | 16 | 0 | 23 | 0 | 0 |
| [percolator-accounting](port/percolator-accounting.md) | 35 | 35 | 0 | 0 | 0 | 0 |
| [residual-distributor](port/residual-distributor.md) | 56 | 40 | 0 | 16 | 0 | 0 |
| [setup](port/setup.md) | 4 | 4 | 0 | 0 | 0 | 0 |
| [sim](port/sim.md) | 0 | 0 | 0 | 0 | 0 | 0 |
| [subledger](port/subledger.md) | 68 | 43 | 0 | 25 | 0 | 0 |
| [twap](port/twap.md) | 118 | 118 | 0 | 0 | 0 | 0 |
| [twap-program](port/twap-program.md) | 62 | 27 | 0 | 35 | 0 | 0 |
| **Total** | **431** | 309 | 0 | 122 | 0 | 0 |

See the [signed instruction inventory](RUNTIME_COVERAGE.md) for executable coverage. Rows with sBPF and test links have a compiled handler exercised in a signed local LiteSVM bank. Market initialization uses a recording callee and a [separate Rust v16 comparison](RUNTIME.md#v16-market-initialization). The setter and lock tests use initialized fixture accounts. These tests do not establish equivalence with the Rust programs.

## Integration boundary

The [typed governance entrypoint](dispatch/Percolator/GovernanceModule.lean) targets the separate [Percolator Lean consumer](INTEGRATION.md). It produces or vetoes GVRP receipts for Incentives. That test does not count as a port of the Rust genesis ballot, custody or TWAP programs.

## Reproduce

Run after `node scripts/test.mjs`. The reader tests require 64-bit Rust and Cargo. Cargo fetches the pinned Percolator engine and locked dependencies on the first run.

With the [pinned tools and checkouts](.github/workflows/verify.yml) and the Lean modules built, run

```sh
python -Bs scripts/parity.py build/original --check
python -Bs scripts/differential.py build/original
```

To review a new mapping, edit `scripts/parity.py` and regenerate without `--check`. CI validates the source pin, inventory, unique Lean targets, line links and generated files. Mappings are reviewed by hand. A name match alone cannot verify behavior.
