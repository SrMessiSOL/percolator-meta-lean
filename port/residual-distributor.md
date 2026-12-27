# residual-distributor

[Inventory and definitions](../PORTING.md)

Bind counters to live or archived portfolios and implement reward custody and claims.

| Rust symbol | File | Evidence | Lean counterpart |
|---|---|---|---|
| [`points_to_amount`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L150-L184) | src/lib.rs L150 | Compared | [`DecisionGov.Rewards.pointsToAmount`](../DecisionGov/Rewards.lean#L52) |
| [`replace_cohort_points`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L186-L192) | src/lib.rs L186 | Model | [`DecisionGov.Rewards.replaceCohortPoints`](../DecisionGov/Rewards.lean#L55) |
| [`cap_residual_points`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L196-L210) | src/lib.rs L196 | Model | [`DecisionGov.Rewards.capResidualPoints`](../DecisionGov/Rewards.lean#L59) |
| [`trader_live_cap`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L212-L220) | src/lib.rs L212 | Compared | [`DecisionGov.Rewards.traderLiveCap`](../DecisionGov/Rewards.lean#L67) |
| [`read_u128`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L227-L232) | src/lib.rs L227 | Missing | — |
| [`validate_subledger_position`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L262-L277) | src/lib.rs L262 | Missing | — |
| [`read_subledger_principal`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L281-L292) | src/lib.rs L281 | Missing | — |
| [`read_terminal_return_snapshot`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L294-L315) | src/lib.rs L294 | Missing | — |
| [`read_subledger_start_slot`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L319-L324) | src/lib.rs L319 | Missing | — |
| [`capital_points`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L327-L333) | src/lib.rs L327 | Model | [`DecisionGov.Rewards.capitalPoints`](../DecisionGov/Rewards.lean#L71) |
| [`read_portfolio_residual`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L365-L371) | src/lib.rs L365 | Missing | — |
| [`residual_counter`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L373-L379) | src/lib.rs L373 | Model | [`DecisionGov.Rewards.residualCounter`](../DecisionGov/Rewards.lean#L82) |
| [`read_portfolio_funding_flow`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L383-L390) | src/lib.rs L383 | Missing | — |
| [`funding_payer_counter`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L393-L395) | src/lib.rs L393 | Model | [`DecisionGov.Rewards.fundingPayerCounter`](../DecisionGov/Rewards.lean#L70) |
| [`floor_log2`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L429-L435) | src/lib.rs L429 | Compared | [`DecisionGov.Rewards.floorLog2`](../DecisionGov/Rewards.lean#L72) |
| [`Config::deserialize`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L513-L649) | src/lib.rs L513 | Missing | — |
| [`Config::serialize`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L650-L726) | src/lib.rs L650 | Missing | — |
| [`Config::market_allowed`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L729-L738) | src/lib.rs L729 | Missing | — |
| [`Config::market_index`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L739-L748) | src/lib.rs L739 | Missing | — |
| [`Config::market_at`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L749-L757) | src/lib.rs L749 | Missing | — |
| [`Config::pool_allowed`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L758-L772) | src/lib.rs L758 | Missing | — |
| [`Config::trader_bps`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L774-L780) | src/lib.rs L774 | Model | [`DecisionGov.Rewards.traderBps`](../DecisionGov/Rewards.lean#L39) |
| [`Config::cohort_supply`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L782-L792) | src/lib.rs L782 | Model | [`DecisionGov.Rewards.cohortSupply`](../DecisionGov/Rewards.lean#L42) |
| [`Config::cohort_points_mut`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L794-L803) | src/lib.rs L794 | Part | [`DecisionGov.Rewards.cohortPoints`](../DecisionGov/Rewards.lean#L121) |
| [`Config::frozen_cohort_points`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L805-L814) | src/lib.rs L805 | Part | [`DecisionGov.Rewards.cohortPoints`](../DecisionGov/Rewards.lean#L121) |
| [`PortfolioArchive::empty`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L836-L852) | src/lib.rs L836 | Missing | — |
| [`PortfolioArchive::deserialize`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L854-L873) | src/lib.rs L854 | Missing | — |
| [`PortfolioArchive::serialize`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L875-L890) | src/lib.rs L875 | Missing | — |
| [`PortfolioArchive::validate_identity`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L892-L907) | src/lib.rs L892 | Missing | — |
| [`PortfolioArchive::add_live`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L909-L942) | src/lib.rs L909 | Missing | — |
| [`PortfolioArchive::totals_with_live`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L944-L991) | src/lib.rs L944 | Missing | — |
| [`Stake::deserialize`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1025-L1050) | src/lib.rs L1025 | Missing | — |
| [`Stake::serialize`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1051-L1071) | src/lib.rs L1051 | Missing | — |
| [`pk`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1074-L1076) | src/lib.rs L1074 | Missing | — |
| [`portfolio_archive_address`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1078-L1094) | src/lib.rs L1078 | Missing | — |
| [`read_live_portfolio_snapshot`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1096-L1111) | src/lib.rs L1096 | Missing | — |
| [`archive_for_identity`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1113-L1141) | src/lib.rs L1113 | Missing | — |
| [`retired_market_address`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1143-L1153) | src/lib.rs L1143 | Missing | — |
| [`market_is_retired`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1155-L1180) | src/lib.rs L1155 | Missing | — |
| [`portfolio_totals`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1182-L1285) | src/lib.rs L1182 | Missing | — |
| [`portfolio_market_for_stake`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1287-L1359) | src/lib.rs L1287 | Missing | — |
| [`config_seeds`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1361-L1363) | src/lib.rs L1361 | Missing | — |
| [`stake_family`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1365-L1373) | src/lib.rs L1365 | Model | [`DecisionGov.Rewards.family`](../DecisionGov/Rewards.lean#L23) |
| [`stake_seeds`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1375-L1388) | src/lib.rs L1375 | Missing | — |
| [`process_instruction`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1394-L1412) | src/lib.rs L1394 | Missing | — |
| [`create_pda`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1414-L1444) | src/lib.rs L1414 | Missing | — |
| [`archive_portfolio`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1454-L1532) | src/lib.rs L1454 | Missing | — |
| [`init`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1537-L1741) | src/lib.rs L1537 | Missing | — |
| [`init_reward_epoch`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1755-L1941) | src/lib.rs L1755 | Part | [`DecisionGov.Rewards.initRewardEpoch`](../DecisionGov/Rewards.lean#L124) |
| [`register_start`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L1950-L2169) | src/lib.rs L1950 | Part | [`DecisionGov.Rewards.registerStart`](../DecisionGov/Rewards.lean#L132) |
| [`crystallize`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L2173-L2413) | src/lib.rs L2173 | Part | [`DecisionGov.Rewards.crystallize`](../DecisionGov/Rewards.lean#L162) |
| [`freeze`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L2424-L2508) | src/lib.rs L2424 | Part | [`DecisionGov.Rewards.freeze`](../DecisionGov/Rewards.lean#L185) |
| [`claim`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L2530-L2871) | src/lib.rs L2530 | Part | [`DecisionGov.Rewards.claim`](../DecisionGov/Rewards.lean#L221) |
| [`take_u64`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L2873-L2877) | src/lib.rs L2873 | Missing | — |
| [`take_u16`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L2878-L2882) | src/lib.rs L2878 | Missing | — |
| [`take_pubkey`](https://github.com/aeyakovenko/percolator-meta/blob/d1a147cc36d3302fc2115d77a8adae7b4fa87241/residual-distributor/src/lib.rs#L2883-L2887) | src/lib.rs L2883 | Missing | — |
