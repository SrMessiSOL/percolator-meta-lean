# twap-program

[Inventory and definitions](../PORTING.md)

Implement the on-chain book, escrow and buy/burn CPIs, shutdown and legacy exits.

| Rust symbol | File | Evidence | Lean counterpart |
|---|---|---|---|
| [`canonical_token_account`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L60-L66) | src/lib.rs L60 | Missing | — |
| [`bidder_coin_ata`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L68-L70) | src/lib.rs L68 | Missing | — |
| [`config_seeds`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L220-L233) | src/lib.rs L220 | Missing | — |
| [`authority_seeds`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L246-L248) | src/lib.rs L246 | Missing | — |
| [`squads_default_vault`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L252-L258) | src/lib.rs L252 | Missing | — |
| [`perc_vault_authority`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L260-L262) | src/lib.rs L260 | Missing | — |
| [`create_pda_robust`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L271-L299) | src/lib.rs L271 | Missing | — |
| [`validate_metadao_squads_control`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L306-L345) | src/lib.rs L306 | Model | [`DecisionGov.Setup.TWAP.validateMetadaoSquadsControl`](../DecisionGov/Setup.lean#L111) |
| [`read_asset_insurance`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L354-L357) | src/lib.rs L354 | Missing | — |
| [`Config::deserialize`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L426-L497) | src/lib.rs L426 | Missing | — |
| [`Config::serialize`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L499-L549) | src/lib.rs L499 | Missing | — |
| [`validate_exit_config`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L554-L563) | src/lib.rs L554 | Missing | — |
| [`process_instruction`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L569-L605) | src/lib.rs L569 | Missing | — |
| [`process_init_config`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L613-L735) | src/lib.rs L613 | Part | [`DecisionGov.Setup.TWAP.initAuthorityGate`](../DecisionGov/Setup.lean#L132) |
| [`process_reconfigure`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L743-L785) | src/lib.rs L743 | Missing | — |
| [`process_set_economics`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L803-L871) | src/lib.rs L803 | Missing | — |
| [`process_set_reserved_floor`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L879-L923) | src/lib.rs L879 | Missing | — |
| [`process_accept_operator`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L938-L963) | src/lib.rs L938 | Missing | — |
| [`process_accept_from_subledger`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L973-L1006) | src/lib.rs L973 | Missing | — |
| [`process_accept_custody`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L1009-L1175) | src/lib.rs L1009 | Missing | — |
| [`process_return_to_subledger`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L1192-L1427) | src/lib.rs L1192 | Missing | — |
| [`process_return_resolved_protocol_insurance`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L1442-L1641) | src/lib.rs L1442 | Missing | — |
| [`process_return_resolved_asset0_backing`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L1652-L1763) | src/lib.rs L1652 | Missing | — |
| [`process_donate_insurance`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L1773-L1871) | src/lib.rs L1773 | Missing | — |
| [`process_set_market_fees`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L1882-L1967) | src/lib.rs L1882 | Missing | — |
| [`process_restart_asset0`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L1977-L2043) | src/lib.rs L1977 | Missing | — |
| [`BookLayout::size`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2103-L2105) | src/lib.rs L2103 | Missing | — |
| [`BookLayout::slot_off`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2107-L2109) | src/lib.rs L2107 | Missing | — |
| [`BookLayout::has_cancel_clock`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2111-L2113) | src/lib.rs L2111 | Missing | — |
| [`book_rd_u128`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2137-L2139) | src/lib.rs L2137 | Missing | — |
| [`book_wr_u128`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2140-L2142) | src/lib.rs L2140 | Missing | — |
| [`book_rd_u64`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2143-L2145) | src/lib.rs L2143 | Missing | — |
| [`book_rd_key`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2146-L2148) | src/lib.rs L2146 | Missing | — |
| [`slot_off`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2149-L2151) | src/lib.rs L2149 | Missing | — |
| [`decode_book_header`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2174-L2209) | src/lib.rs L2174 | Missing | — |
| [`load_book_header`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2211-L2213) | src/lib.rs L2211 | Missing | — |
| [`load_exit_book_header`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2217-L2232) | src/lib.rs L2217 | Missing | — |
| [`cmp_bid`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2240-L2242) | src/lib.rs L2240 | Compared | [`DecisionGov.Auction.cmpBid`](../DecisionGov/Auction.lean#L19) |
| [`wide_product`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2246-L2261) | src/lib.rs L2246 | Compared | [`DecisionGov.Auction.wideProduct`](../DecisionGov/Auction.lean#L23) |
| [`cmp_rate`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2266-L2268) | src/lib.rs L2266 | Compared | [`DecisionGov.Auction.cmpRate`](../DecisionGov/Auction.lean#L25) |
| [`gcd_u64`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2272-L2285) | src/lib.rs L2272 | Missing | — |
| [`mul_div_floor`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2287-L2292) | src/lib.rs L2287 | Compared | [`DecisionGov.Auction.mulDivFloor`](../DecisionGov/Auction.lean#L34) |
| [`executable_integer_pair`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2294-L2320) | src/lib.rs L2294 | Model | [`DecisionGov.Auction.executableIntegerPair`](../DecisionGov/Auction.lean#L44) |
| [`simplest_interval_fraction`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2333-L2439) | src/lib.rs L2333 | Model | [`DecisionGov.Auction.simplestIntervalFraction`](../DecisionGov/Auction.lean#L64) |
| [`consider_larger_pair`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2441-L2452) | src/lib.rs L2441 | Model | [`DecisionGov.Auction.considerLargerPair`](../DecisionGov/Auction.lean#L95) |
| [`max_executable_integer_pair`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2462-L2752) | src/lib.rs L2462 | Model | [`DecisionGov.Auction.maxExecutableIntegerPair`](../DecisionGov/Auction.lean#L175) |
| [`as_u64`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2754-L2756) | src/lib.rs L2754 | Missing | — |
| [`spl_transfer`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2760-L2789) | src/lib.rs L2760 | Missing | — |
| [`spl_burn_signed`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2793-L2822) | src/lib.rs L2793 | Missing | — |
| [`require_squads_vault`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2825-L2833) | src/lib.rs L2825 | Missing | — |
| [`load_coin_sink`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2835-L2847) | src/lib.rs L2835 | Missing | — |
| [`validate_coin_sink_configuration`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2849-L2855) | src/lib.rs L2849 | Missing | — |
| [`validate_clean_owner_token_account`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2857-L2876) | src/lib.rs L2857 | Missing | — |
| [`process_init_book`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L2889-L3054) | src/lib.rs L2889 | Missing | — |
| [`process_set_reserve`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L3058-L3089) | src/lib.rs L3058 | Missing | — |
| [`process_set_coin_sink`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L3096-L3150) | src/lib.rs L3096 | Missing | — |
| [`process_set_bid_fee`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L3155-L3186) | src/lib.rs L3155 | Missing | — |
| [`process_place_bid`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L3195-L3410) | src/lib.rs L3195 | Missing | — |
| [`process_execute`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L3422-L4154) | src/lib.rs L3422 | Missing | — |
| [`process_claim`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L4163-L4270) | src/lib.rs L4163 | Missing | — |
| [`process_cancel_bid`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L4283-L4395) | src/lib.rs L4283 | Missing | — |
| [`process_shutdown`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/twap-program/src/lib.rs#L4403-L4449) | src/lib.rs L4403 | Missing | — |
