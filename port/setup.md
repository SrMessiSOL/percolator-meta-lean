# setup

[Inventory and definitions](../PORTING.md)

Run the Lean-generated initialization plan against a bank and compare instruction bytes.

| Rust symbol | File | Evidence | Lean counterpart |
|---|---|---|---|
| [`raw_supply`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/setup/src/lib.rs#L29-L33) | src/lib.rs L29 | Compared | [`DecisionGov.Setup.rawSupply`](../DecisionGov/Setup.lean#L20) |
| [`default_raw_supply`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/setup/src/lib.rs#L36-L38) | src/lib.rs L36 | Model | [`DecisionGov.Setup.defaultRawSupply`](../DecisionGov/Setup.lean#L37) |
| [`init_fixed_supply_coin_ixs`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/setup/src/lib.rs#L51-L114) | src/lib.rs L51 | Model | [`DecisionGov.Setup.initFixedSupplyCoinIxs`](../DecisionGov/Setup.lean#L78) |
| [`default_init_coin_ixs`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/setup/src/lib.rs#L117-L133) | src/lib.rs L117 | Model | [`DecisionGov.Setup.defaultInitCoinIxs`](../DecisionGov/Setup.lean#L96) |
