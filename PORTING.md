# Rust to Lean function inventory

Reference [aeyakovenko/percolator-meta at `d1a147cc36d3`](https://github.com/aeyakovenko/percolator-meta/tree/d1a147cc36d3302fc2115d77a8adae7b4fa87241).
The 431 functions outside tests include private helpers, methods, nested functions and declarations. The [separate list](port/tests.tsv) contains 1,021 functions in tests, including helpers. The parser reads tracked Rust sources before macro expansion. It separates test directories, `#[test]` and `#[cfg(test)]` subtrees. It does not evaluate feature flags.

Each crate links to a row for every function with its original source and a Lean counterpart where available. Rows measure different kinds of evidence. Adding them together would overstate functional parity.

- **Compared** means the [differential runner](scripts/differential.py) executes the pinned Rust function and checks the Lean result on finite inputs. The [output](results/differential.txt) counts rows, not proofs. The harness supplies type aliases, constants, a minimal error type and stand-ins for keys, account metadata and instructions. The 40 v16 functions include helpers exercised through the builders. Checks compare success or rejection and returned values without distinguishing error codes. This does not establish equivalence for all inputs.
- **Model** maps to a Lean calculation, codec, state transition or instruction plan. Runtime facts such as address derivation may come from the caller. These mappings still need cross-checks against Rust.
- **Part** covers a subset of the function. See the crate notes for missing account checks, side effects or runtime integration.
- **Alternate** uses a different account format or lifecycle for a related operation.
- **Missing** has no reviewed counterpart in this inventory.

| Crate | Source functions | Compared | Model | Part | Alternate | Missing |
|---|---:|---:|---:|---:|---:|---:|
| [distribution](port/distribution.md) | 22 | 1 | 9 | 12 | 0 | 0 |
| [genesis-vote](port/genesis-vote.md) | 27 | 1 | 15 | 11 | 0 | 0 |
| [market-controller](port/market-controller.md) | 39 | 1 | 10 | 28 | 0 | 0 |
| [percolator-accounting](port/percolator-accounting.md) | 35 | 1 | 15 | 19 | 0 | 0 |
| [residual-distributor](port/residual-distributor.md) | 56 | 3 | 36 | 17 | 0 | 0 |
| [setup](port/setup.md) | 4 | 1 | 3 | 0 | 0 | 0 |
| [sim](port/sim.md) | 0 | 0 | 0 | 0 | 0 | 0 |
| [subledger](port/subledger.md) | 68 | 22 | 17 | 29 | 0 | 0 |
| [twap](port/twap.md) | 118 | 46 | 65 | 7 | 0 | 0 |
| [twap-program](port/twap-program.md) | 62 | 11 | 16 | 35 | 0 | 0 |
| **Total** | **431** | 87 | 186 | 158 | 0 | 0 |

Rows with sBPF and test links have a compiled handler exercised in a signed local LiteSVM bank. Market initialization uses a recording callee and a [separate Rust v16 comparison](RUNTIME.md#v16-market-initialization). The setter and lock tests use initialized fixture accounts. These tests do not establish equivalence with the Rust programs.

## Integration boundary

The [governance entrypoint](Percolator/GovernanceModule.lean) targets the separate [Percolator Lean consumer](INTEGRATION.md). It produces or vetoes GVRP receipts for Incentives. That test does not count as a port of the Rust genesis ballot, custody or TWAP programs.

## Reproduce

With the [pinned tools and checkouts](.github/workflows/verify.yml) and the Lean modules built, run

```sh
python -Bs scripts/parity.py build/original --check
python -Bs scripts/differential.py build/original
```

To review a new mapping, edit `scripts/parity.py` and regenerate without `--check`. CI validates the source pin, inventory, unique Lean targets, line links and generated files. Mappings are reviewed by hand. A name match alone cannot verify behavior.
