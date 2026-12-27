# setup

[Inventory and definitions](../PORTING.md)

The [SDK comparison](../scripts/setup_reference.rs) checks all six instructions including rent, keys, privileges and data. Execution of these plans in a bank remains separate.

| Rust symbol | File | Evidence | Lean counterpart |
|---|---|---|---|
| [`raw_supply`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/setup/src/lib.rs#L29-L33) | src/lib.rs L29 | Compared | [`DecisionGov.Setup.rawSupply`](../DecisionGov/Setup.lean#L20) |
| [`default_raw_supply`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/setup/src/lib.rs#L36-L38) | src/lib.rs L36 | Compared | [`DecisionGov.Setup.defaultRawSupply`](../DecisionGov/Setup.lean#L37) |
| [`init_fixed_supply_coin_ixs`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/setup/src/lib.rs#L51-L114) | src/lib.rs L51 | Compared | [`DecisionGov.Setup.initFixedSupplyCoinIxs`](../DecisionGov/Setup.lean#L78) |
| [`default_init_coin_ixs`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/setup/src/lib.rs#L117-L133) | src/lib.rs L117 | Compared | [`DecisionGov.Setup.defaultInitCoinIxs`](../DecisionGov/Setup.lean#L96) |
