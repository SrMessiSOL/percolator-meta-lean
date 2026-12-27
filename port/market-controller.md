# market-controller

[Inventory and definitions](../PORTING.md)

Implement the authority CPIs, custody handoffs, owner-specific returns and retirement.

| Rust symbol | File | Evidence | Lean counterpart |
|---|---|---|---|
| [`controller_address`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L115-L129) | src/lib.rs L115 | Missing | — |
| [`asset_generation_witness_address`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L132-L146) | src/lib.rs L132 | Missing | — |
| [`shutdown_insurance_operator_address`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L148-L157) | src/lib.rs L148 | Missing | — |
| [`retired_market_address`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L159-L171) | src/lib.rs L159 | Missing | — |
| [`retired_market_marker_state`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L173-L201) | src/lib.rs L173 | Missing | — |
| [`create_pda`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L203-L239) | src/lib.rs L203 | Missing | — |
| [`controller_bump`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L241-L264) | src/lib.rs L241 | Part | [`DecisionGov.Controller.controllerBound`](../DecisionGov/Controller.lean#L49) |
| [`signer_seeds`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L266-L279) | src/lib.rs L266 | Missing | — |
| [`validate_twap_custody_admin`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L285-L363) | src/lib.rs L285 | Missing | — |
| [`validate_subledger_custody_admin`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L365-L430) | src/lib.rs L365 | Missing | — |
| [`validate_constrained_custody_admin`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L432-L463) | src/lib.rs L432 | Missing | — |
| [`admin_tag_allowed`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L469-L485) | src/lib.rs L469 | Compared | [`DecisionGov.Controller.adminTagAllowed`](../DecisionGov/Controller.lean#L45) |
| [`validate_admin_instruction_data`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L487-L530) | src/lib.rs L487 | Model | [`DecisionGov.Controller.validateAdminInstructionData`](../DecisionGov/Controller.lean#L69) |
| [`validate_trade_fee_update`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L532-L550) | src/lib.rs L532 | Model | [`DecisionGov.Controller.validateTradeFeeUpdate`](../DecisionGov/Controller.lean#L79) |
| [`validate_permissionless_resolve_update`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L552-L582) | src/lib.rs L552 | Model | [`DecisionGov.Controller.validatePermissionlessResolveUpdate`](../DecisionGov/Controller.lean#L85) |
| [`restart_asset_index`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L584-L597) | src/lib.rs L584 | Model | [`DecisionGov.Controller.restartAssetIndex`](../DecisionGov/Controller.lean#L91) |
| [`generation_bound_asset`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L602-L662) | src/lib.rs L602 | Model | [`DecisionGov.Controller.generationBoundAsset`](../DecisionGov/Controller.lean#L103) |
| [`process_instruction`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L664-L695) | src/lib.rs L664 | Missing | — |
| [`process_proxy_admin`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L700-L834) | src/lib.rs L700 | Part | [`DecisionGov.Controller.processProxyAdmin`](../DecisionGov/Controller.lean#L153) |
| [`validate_reclaim_token_accounts`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L836-L862) | src/lib.rs L836 | Missing | — |
| [`forward_and_close_token_account`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L864-L908) | src/lib.rs L864 | Missing | — |
| [`forward_exact_and_close_if_empty`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L910-L964) | src/lib.rs L910 | Missing | — |
| [`validate_provider_return_token_accounts`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L966-L1001) | src/lib.rs L966 | Missing | — |
| [`validate_controller_insurance_return`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1003-L1035) | src/lib.rs L1003 | Missing | — |
| [`withdraw_backing_earnings`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1038-L1083) | src/lib.rs L1038 | Missing | — |
| [`withdraw_backing_principal`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1086-L1130) | src/lib.rs L1086 | Missing | — |
| [`reject_shutdown_return_after_stale_resolution_matures`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1132-L1141) | src/lib.rs L1132 | Missing | — |
| [`process_return_shutdown_backing`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1155-L1266) | src/lib.rs L1155 | Missing | — |
| [`process_return_shutdown_insurance`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1284-L1493) | src/lib.rs L1284 | Missing | — |
| [`rotate_asset_role_to_controller`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1495-L1525) | src/lib.rs L1495 | Missing | — |
| [`process_return_resolved_asset_insurance`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1541-L1686) | src/lib.rs L1541 | Missing | — |
| [`process_return_resolved_asset_backing`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1698-L1853) | src/lib.rs L1698 | Missing | — |
| [`process_return_resolved_asset0_backing`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L1869-L2024) | src/lib.rs L1869 | Missing | — |
| [`process_close_resolved_portfolio`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L2041-L2178) | src/lib.rs L2041 | Missing | — |
| [`process_close_market_and_reclaim`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L2197-L2365) | src/lib.rs L2197 | Missing | — |
| [`process_init_market`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L2374-L2438) | src/lib.rs L2374 | Missing | — |
| [`process_grant_genesis_pool`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L2443-L2537) | src/lib.rs L2443 | Missing | — |
| [`process_accept_market_authority`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L2556-L2713) | src/lib.rs L2556 | Missing | — |
| [`process_donate_insurance`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/market-controller/src/lib.rs#L2723-L2835) | src/lib.rs L2723 | Missing | — |
