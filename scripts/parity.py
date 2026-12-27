"""Index every Rust function in the pinned tree and check the Lean crosswalk.

Use Python 3.13, tree-sitter==0.25.2, tree-sitter-rust==0.24.0. No cargo build.
"""
from collections import Counter
from pathlib import Path
from subprocess import check_output
import argparse
import re

import tree_sitter_rust
from tree_sitter import Language, Parser

ROOT = Path(__file__).resolve().parents[1]
PIN = "d1a147cc36d3302fc2115d77a8adae7b4fa87241"
LINK = "https://github.com/aeyakovenko/percolator-meta/blob/" + PIN + "/"
PARSER = Parser(Language(tree_sitter_rust.language()))


def source_functions(repo):
    def git(*args):
        return check_output(["git", "-c", f"safe.directory={repo.as_posix()}", *args], cwd=repo)
    if git("rev-parse", "HEAD").decode().strip() != PIN or git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError("Use the clean pinned checkout of percolator-meta")
    for path in sorted(git("ls-files", "*.rs").decode().splitlines()):
        raw = (repo / path).read_bytes()
        # tree-sitter-rust 0.24 mistakes this identifier for a raw borrow.
        # The pinned test has five such calls. Preserve byte and line offsets.
        if path == "twap-program/tests/chain.rs":
            raw = raw.replace(b"extend_from_slice(&raw);", b"extend_from_slice(&buf);")
        tree = PARSER.parse(raw)
        if tree.root_node.has_error:
            raise ValueError("Rust parse error in " + path)

        def walk(node, scope, testing):
            prev = node.prev_named_sibling
            while prev and prev.type in ("attribute_item", "line_comment", "block_comment"):
                if prev.type == "attribute_item" and re.sub(rb"\s+", b"", prev.text) in (b"#[cfg(test)]", b"#[test]"):
                    testing = True
                prev = prev.prev_named_sibling
            if node.type == "impl_item":
                ty = node.child_by_field_name("type").text.decode()
                trait = node.child_by_field_name("trait")
                scope += (ty + (" as " + trait.text.decode() if trait else ""),)
            elif node.type in ("mod_item", "trait_item", "function_item", "function_signature_item"):
                scope += (node.child_by_field_name("name").text.decode(),)
            if node.type in ("function_item", "function_signature_item"):
                yield path, node.start_point.row + 1, node.end_point.row + 1, "::".join(scope), testing
            for child in node.named_children:
                yield from walk(child, scope, testing)

        yield from walk(tree.root_node, (), "/tests/" in path)

# A source-level match is not evidence of an executable on-chain replacement.
# "Compared" is reserved for the functions executed by differential.py.
V16_COMPARE = set("""
    HlPostDiscountFees::base_perps HlPostDiscountFees::symmetric_post_discount
    HlPostDiscountFees::symmetric_milli_bps HlPostDiscountFees::symmetric_bps_ceiling
    HlPostDiscountFees::symmetric_bps_floor InitMarketConfig::default_permissionless
    push_u16 push_u64 push_u128 encode_top_up_insurance encode_init_market
    encode_top_up_backing_bucket encode_update_authority encode_update_asset_authority
    encode_update_insurance_policy encode_update_backing_fee_policy encode_update_fee_redirect_policy
    encode_update_trade_fee_policy encode_update_market_init_fee_policy encode_withdraw_backing_bucket
    encode_withdraw_insurance encode_withdraw_insurance_domain encode_sync_backing_domain_ledger
    encode_sync_insurance_ledger init_market_ix top_up_insurance_ix top_up_backing_bucket_ix
    withdraw_insurance_ix withdraw_insurance_domain_ix update_authority_ix update_asset_authority_ix
    update_insurance_policy_ix update_backing_fee_policy_ix update_fee_redirect_policy_ix
    update_trade_fee_policy_ix update_market_init_fee_policy_ix default_hl_trade_fee_policy_ix
    hl_post_discount_symmetric_trade_fee_policy_ix default_permissionless_market_init_fee_ix
    default_market_0_fee_capture_ixs
""".split())
ACCOUNT_READERS = set("""
    PortfolioRewardSnapshot::has_reward_telemetry bytes read_u16 read_u32 read_u64 read_u128
    validate_header validate_market read_portfolio_reward_snapshot
    read_portfolio_reward_snapshot_for_cleanup read_portfolio_reward_snapshot_inner
    validate_asset market_slot_counts asset_wrapper_offset asset_engine_offset
    read_market_authority read_maintenance_fee_per_slot read_permissionless_market_init_fee
    read_trade_fee_base_bps read_permissionless_resolve_policy permissionless_resolution_matured
    all_secondary_assets_retired market_is_resolved_and_empty market_is_live
    asset_has_position_or_loss_state read_asset_backing_balances read_asset_backing_authority
    read_asset_market_id read_asset_insurance_authority read_asset_insurance_operator
    read_asset_admin read_asset_insurance_balance read_asset_insurance_remaining
""".split())
SURPLUS_COMPARE = set("""
    Market0Surplus::surplus Market0Surplus::buy_burn_budget Market0Surplus::buy_burn_budget_at_bps
    Market0Surplus::retained_surplus Market0Surplus::retained_surplus_at_bps
    Market0Insurance::new Market0Insurance::new_with_buy_burn_bps Market0Insurance::surplus
    Market0Insurance::expected_floor Market0Insurance::withdrawable_surplus Market0Insurance::snapshot
    Market0Insurance::record_profit Market0Insurance::set_surplus_buy_burn_bps
    Market0Insurance::record_loss Market0Insurance::pull_surplus
    RegisteredBid::new RegisteredBid::pending_coin_for_usdc RegisteredBid::remaining_usdc
    RegisteredBid::remaining_coin RegisteredBid::coin_for_fill
    TwapBuyBurnSchedule::new TwapBuyBurnSchedule::new_with_buy_burn_bps
    TwapBuyBurnSchedule::market_0_default TwapBuyBurnSchedule::market_0_default_with_buy_burn_bps
    TwapBuyBurnSchedule::new_interval TwapBuyBurnSchedule::new_interval_with_buy_burn_bps
    TwapBuyBurnSchedule::budget_released_by TwapBuyBurnSchedule::next_interval_target_after
    TwapBuyBurnState::new TwapBuyBurnState::executable_budget TwapBuyBurnState::next_releasable_budget_by
    TwapBuyBurnState::execute TwapBuyBurnState::plan_execution top_bid_indices rankable_bid
    compare_bid_quality validate_fresh_bid compare_fraction apply_reversal
    validate_twap_interval_count validate_surplus_buy_burn_bps
""".split())
BID_COMPARE = set("""
    default_market_0_pair default_market_risk_config associated_token_program_id
    derive_associated_token_address derive_bid_escrow_pda TwapAuthorityChain::new
    TwapAuthorityChain::pda_bump_seed TwapProgramConfig::initialize
    TwapProgramConfig::initialize_with_buy_burn_bps TwapProgramConfig::reconfigure_domain
    TwapProgramConfig::reconfigure_surplus_buy_burn_bps TwapProgramConfig::rotate_twap_program
    TwapProgramConfig::market_0_default_schedule TwapProgramConfig::percolator_withdraw_accounts
    TwapProgramConfig::accept_bids_permissionlessly TwapWithdrawAccounts::validate_for_market
    BidRefundAtaSnapshot::valid_for BidRefundAtaSnapshot::validate RegisteredBid::with_refund_ata
    EvictedBid::from_entry BidBook::new BidBook::place_bid BidBook::withdraw_bid
    BidBook::close_bid_escrow BidBook::reusable_slot BidBook::active_bid_index_for
    BidBook::weakest_active_bid require_nonzero ReusableTwapProgram::initialize_market_0_default
    ReusableTwapProgram::initialize_with_schedule ReusableTwapProgram::accept_bids_permissionlessly
    ReusableTwapProgram::rotate_twap_program ReusableTwapProgram::pulled_from_insurance
    ReusableTwapProgram::burned_coin_atoms
""".split())
REWARD_COMPARE = set("""
    replace_cohort_points cap_residual_points read_u128 validate_subledger_position read_subledger_principal
    read_terminal_return_snapshot read_subledger_start_slot capital_points read_portfolio_residual residual_counter
    read_portfolio_funding_flow funding_payer_counter Config::deserialize Config::serialize Config::market_allowed
    Config::market_index Config::market_at Config::pool_allowed Config::trader_bps Config::cohort_supply
    Config::cohort_points_mut Config::frozen_cohort_points PortfolioArchive::empty PortfolioArchive::deserialize
    PortfolioArchive::serialize PortfolioArchive::validate_identity PortfolioArchive::add_live
    PortfolioArchive::totals_with_live Stake::deserialize Stake::serialize pk config_seeds stake_family stake_seeds
    take_u64 take_u16 take_pubkey
""".split())
GENESIS_COMPARE = set("""
    config_seeds ballot_seeds sub_position_seeds proposal_seeds Config::deserialize Config::serialize
    read_bootstrap_schedule Ballot::deserialize Ballot::serialize Ballot::has_live_ballot read_sub_position
    read_sub_pool_outstanding terminal_refund_start_slot ProposalVote::deserialize ProposalVote::serialize
""".split())
DISTRIBUTION_COMPARE = set("""
    config_seeds proposal_seeds Config::deserialize Config::serialize Config::is_sealed
    ProposalHeader::deserialize ProposalHeader::serialize take_u64 take_u32
""".split())
CONTROLLER_COMPARE = set("""
    controller_address asset_generation_witness_address shutdown_insurance_operator_address
    retired_market_address signer_seeds validate_admin_instruction_data validate_trade_fee_update
    validate_permissionless_resolve_update restart_asset_index generation_bound_asset
    retired_market_marker_state controller_bump validate_twap_custody_admin
    validate_subledger_custody_admin validate_constrained_custody_admin
""".split())
TWAP_PROGRAM_COMPARE = set("""
    config_seeds authority_seeds validate_metadao_squads_control Config::deserialize Config::serialize
    validate_exit_config BookLayout::size BookLayout::slot_off BookLayout::has_cancel_clock decode_book_header
    load_book_header load_exit_book_header executable_integer_pair simplest_interval_fraction
    consider_larger_pair max_executable_integer_pair
""".split())
COMPARE = {
    "market-controller": CONTROLLER_COMPARE | {"admin_tag_allowed"},
    "subledger": {
        "supported_pool_size", "supported_position_size", "add_mod", "mint_shares",
        "mint_shares_with_virtual_offset", "redeem_shares", "redeem_shares_with_virtual_offset",
        "rate_safe_pool_share_burn", "rate_safe_pool_share_burn_with_virtual_offset",
        "pool_total_shares_after_exit", "require_bounded_share_rounding",
        "require_bounded_share_rounding_with_virtual_offset", "wide_mul_div_rem",
        "wide_mul_div_floor", "wide_mul_div_ceil", "mul_div_floor", "decode_u40", "encode_u40",
        "share_generation_parts", "encode_share_generation", "insurance_virtual_shares", "payout",
        "insurance_domain_balances", "insurance_deposit_domain_delta", "insurance_withdraw_domain_delta",
        "insurance_withdrawal_plan", "begin_fully_impaired_recapitalization", "rescale_insurance_shares",
        "mint_insurance_shares_with_capacity", "move_position_to_current_share_generation",
        "read_u8", "read_u64", "require_full_exit_snapshot", "pool_seeds_full", "position_seeds",
        "Pool::serialize", "Pool::deserialize", "Pool::is_insurance", "Pool::owner_claims_cleared",
        "PoolSeedBytes::new", "PoolSeedBytes::signer_seeds", "Position::serialize", "Position::deserialize",
    },
    "twap-program": TWAP_PROGRAM_COMPARE | {"cmp_bid", "cmp_rate", "wide_product", "mul_div_floor",
                     "slot_off", "book_rd_key", "book_rd_u128", "book_rd_u64", "book_wr_u128",
                     "as_u64","gcd_u64"},
    "percolator-accounting": ACCOUNT_READERS | {"balanced_insurance_domains", "plan_insurance_withdrawal_to_domains"},
    "genesis-vote": GENESIS_COMPARE | {"vote_weight"},
    "distribution": DISTRIBUTION_COMPARE | {"entry_offset"},
    "setup": {"raw_supply", "default_raw_supply", "init_fixed_supply_coin_ixs", "default_init_coin_ixs"},
    "residual-distributor": REWARD_COMPARE | {"points_to_amount", "trader_live_cap", "floor_log2"},
    "twap": V16_COMPARE | SURPLUS_COMPARE | BID_COMPARE | {"floor_log2", "log_time_weight", "mul_div_floor"},
}
GAP = {
    "distribution": (
        "All six [runtime tags](../RUNTIME_COVERAGE.md) have [signed comparisons](../results/distribution-lifecycle.txt) "
        "against Rust. The function totals count separate host comparisons. "
        "The authority may seal a partial allocation directly. Genesis Vote requires 100% of COIN at registration. "
        "See the [Genesis promises](../dispatch/DecisionGov/Distribution/Audit/Genesis.lean) "
        "and [proofs](../dispatch/DecisionGov/Distribution/Proofs/Genesis.lean)."
    ),
    "genesis-vote": "All seven [runtime tags](../RUNTIME.md#genesis-vote) run in one Lean program. Signed replays check account effects and CPI traces against the pinned Rust program. The function totals below count separate host comparisons.",
    "market-controller": "InitMarket calls both a test probe and the [v16 engine](../RUNTIME.md#v16-market-initialization). Other handlers model transfers, custody and retirement with external runtime facts.",
    "percolator-accounting": "The [Rust reader](../scripts/accounting_reference.rs) uses the pinned engine's native field offsets. The [Lean driver](../scripts/AccountingDifferential.lean) supplies its own layout and compares the same synthetic bytes, including read error categories. The production caller must still supply the correct layout and authenticate account owners.",
    "residual-distributor": "Verify live and archived portfolio bindings against real engine layouts and implement account execution for registration, crystallization, freeze and claim.",
    "setup": "The [SDK comparison](../scripts/setup_reference.rs) checks all six instructions including rent, keys, privileges and data. Execution of these plans in a bank remains separate.",
    "sim": "Replay the original farm scenarios against the same market and token accounts.",
    "subledger": "The executables cover locks, principal checks and a [v16 insurance profile](../RUNTIME.md#insurance-pool) including losses, surplus, share resets and the TWAP handoff. Legacy exits, reserved collateral and terminal returns remain outside that profile. A 96-byte position has no persistent lock bit.",
    "twap": "The [surplus driver](../scripts/surplus_reference.rs) compares losses, floor recovery, scheduled pulls and burns. The [bid driver](../scripts/bid_reference.rs) compares book transitions and configuration. Both sides use a [Solana address table](../scripts/bid_fixture.py) indexed by program and individual seeds. Signed escrow and settlement are tracked under twap-program.",
    "twap-program": "The executable covers configuration and book creation, six Squads-controlled setters, live custody handoff and recovery. Remaining work includes resolved-market recovery, bid escrow, auction settlement, burn and shutdown on the runtime.",
}


def camel(s):
    first,*tail = s.split("_")
    return first + "".join(p.capitalize() for p in tail)


def locate(module, ident):
    source = ROOT/'DecisionGov'/(module+'.lean')
    matches = []
    scopes = []
    for line, text in enumerate(source.read_text(encoding="utf8").splitlines(), 1):
        if text.startswith("namespace "):
            scopes.append(text.split()[1])
        elif text.startswith("end ") and scopes:
            scopes.pop()
        m = re.search(r"\b(?:def|abbrev|theorem)\s+([\w.«»]+)",text)
        if m:
            full = ".".join([*scopes,m[1].strip("«»")])
            if full.endswith("."+ident):
                matches.append((line,full))
    if len(matches)!=1:
        raise ValueError(f"check {module} {ident} {matches}")
    line, full = matches[0]
    return f"[\x60{full}\x60](../DecisionGov/{module}.lean#L{line})"


def match(path, line, symbol):
    crate = path.split('/')[0]
    fn = symbol.split('::')[-1]
    direct = camel(fn)

    def model(mod, name=direct, status="Model"):
        if symbol in COMPARE.get(crate, set()):
            status = "Compared"
        return status, locate(mod,name)

    def partial(mod, name=direct):
        return model(mod,name,"Part")

    if crate == "setup":
        return model("Setup")
    if crate == "distribution":
        if fn in ("serialize","deserialize","is_sealed","entry_offset","take_u32","take_u64"):
            return model("MetaWire")
        if fn in ("config_seeds","proposal_seeds"):
            return model("MetaWire","distributionSeeds" if fn=="config_seeds" else "distributionProposalSeeds")
        if fn in ("token_balance","validate_recipient_token_destination"):
            return partial("MetaWire")
        if fn in ("init_config","create_proposal","append_entries","seal_winner","claim","burn_unclaimed",
                  "config_seed_version","invoke_config_signed","process_instruction","create_pda_robust"):
            return partial("LegacyDistribution")
    if crate == "genesis-vote":
        if fn == "config_seeds":
            return model("MetaWire","governanceSeeds")
        if fn in ("serialize","deserialize","ballot_seeds","sub_position_seeds","proposal_seeds",
                  "vote_weight","read_bootstrap_schedule","has_live_ballot","read_sub_position",
                  "read_sub_pool_outstanding","terminal_refund_start_slot"):
            return model("MetaWire")
        if fn in ("validate_config_identity","assert_executed","assert_bootstrap_ended",
                  "retire_terminal_ballot","retract_legacy_vote"):
            return partial("LegacyVote")
        if fn in ("init_config","register_proposal","vote","trigger","process_instruction","create_pda"):
            return partial("LegacyBallot")
    if crate == "percolator-accounting":
        if fn in ("balanced_insurance_domains","plan_insurance_withdrawal_to_domains","has_reward_telemetry"):
            return model("Accounting")
        if fn in ("bytes","read_u16","read_u32","read_u64","read_u128","validate_header","validate_market",
                  "read_market_authority","read_maintenance_fee_per_slot","read_permissionless_market_init_fee",
                  "read_trade_fee_base_bps","read_permissionless_resolve_policy","permissionless_resolution_matured"):
            return model("AccountWire")
        return partial("AccountWire")
    if crate == "market-controller":
        if fn in ("admin_tag_allowed","validate_admin_instruction_data","validate_trade_fee_update",
                  "validate_permissionless_resolve_update","restart_asset_index","generation_bound_asset"):
            return model("Controller")
        if fn in ("controller_address", "asset_generation_witness_address",
                  "shutdown_insurance_operator_address","retired_market_address","signer_seeds"):
            return model("ControllerWire")
        return partial("ControllerWire")
    if crate == "residual-distributor":
        if fn in ("points_to_amount","replace_cohort_points","cap_residual_points","trader_live_cap",
                  "capital_points","residual_counter","funding_payer_counter","floor_log2","trader_bps",
                  "cohort_supply"):
            return model("Rewards")
        if fn == "stake_family":
            return model("Rewards","family")
        if fn in ("register_start","crystallize","freeze","claim"):
            return partial("Rewards")
        if "::" in symbol:
            return model("RewardWire",symbol.split("::")[0]+"."+direct)
        if fn in ("read_u128","read_subledger_principal","read_terminal_return_snapshot",
                  "read_subledger_start_slot","read_portfolio_residual","read_portfolio_funding_flow",
                  "pk","config_seeds","stake_seeds","take_u64","take_u16","take_pubkey"):
            return model("RewardWire")
        return partial("RewardWire")
    if crate == "subledger":
        if fn in ("supported_pool_size", "supported_position_size", "add_mod", "mint_shares",
                  "mint_shares_with_virtual_offset", "redeem_shares", "redeem_shares_with_virtual_offset",
                  "rate_safe_pool_share_burn", "rate_safe_pool_share_burn_with_virtual_offset",
                  "pool_total_shares_after_exit", "require_bounded_share_rounding",
                  "require_bounded_share_rounding_with_virtual_offset"):
            return model("PoolMath")
        if "::" in symbol:
            return model("SubledgerWire",symbol.split("::")[0]+"."+direct)
        if fn in ("decode_u40","encode_u40","mul_div_floor",
                  "wide_mul_div_rem","wide_mul_div_floor","wide_mul_div_ceil","insurance_domain_balances",
                  "insurance_deposit_domain_delta","insurance_withdraw_domain_delta","insurance_withdrawal_plan",
                  "share_generation_parts","encode_share_generation","insurance_virtual_shares","payout"):
            return model("Subledger")
        if fn in ("begin_fully_impaired_recapitalization","rescale_insurance_shares",
                  "mint_insurance_shares_with_capacity","move_position_to_current_share_generation"):
            return partial("Subledger")
        if fn in ("pool_seeds_full","position_seeds","read_u8","read_u64","require_full_exit_snapshot"):
            return model("SubledgerWire")
        if fn in ("canonical_vault_address","pool_seed_version","validate_pool_pda","invoke_signed_for_pool",
                  "read_asset0_insurance","token_balance","validate_owner_token_destination","process_init_pool",
                  "perc_vault_authority","create_pda_robust","process_init_insurance_pool","process_set_vote_lock",
                  "process_accept_operator","process_assert_no_principal","process_assert_principal"):
            return partial("SubledgerWire")
        if fn in ("process_deposit","process_withdraw"):
            return partial("PoolFlow")
        if fn in ("process_instruction","process_insurance_withdraw","process_insurance_withdraw_full",
                  "process_insurance_withdraw_impl","process_return_finalized_position",
                  "process_return_resolved_asset0_backing","process_handoff_to_twap"):
            return partial("PoolExit")
        if fn == "process_insurance_deposit":
            return partial("PoolExit")
    if crate == "twap-program":
        if fn == "validate_metadao_squads_control":
            return model("Setup","validateMetadaoSquadsControl")
        if fn in ("cmp_bid","wide_product","cmp_rate","mul_div_floor","executable_integer_pair",
                  "simplest_interval_fraction","consider_larger_pair","max_executable_integer_pair"):
            return model("Auction")
        if "::" in symbol:
            return model("TwapWire",symbol.split("::")[0]+"."+direct)
        if fn in ("slot_off","book_rd_key","book_rd_u128","book_rd_u64","book_wr_u128","gcd_u64","as_u64"):
            return model("BookWire")
        if fn == "bidder_coin_ata":
            return partial("TwapWire","canonicalTokenAccount")
        if fn in ("spl_transfer","spl_burn_signed"):
            return partial("BookExecution","spl")
        if fn in ("config_seeds","authority_seeds","validate_exit_config","decode_book_header",
                  "load_book_header","load_exit_book_header"):
            return model("TwapWire")
        if fn in ("process_instruction","process_accept_operator","process_accept_from_subledger",
                  "process_accept_custody","process_return_to_subledger","process_return_resolved_protocol_insurance",
                  "process_return_resolved_asset0_backing","process_donate_insurance"):
            return partial("TwapCustody")
        if fn in ("process_execute","perc_vault_authority"):
            return partial("BookExecution")
        if fn == "read_asset_insurance":
            return partial("BookExecution","readSurplus")
        if fn in ("canonical_token_account","squads_default_vault","create_pda_robust",
                  "process_init_config","process_reconfigure","process_set_economics","process_set_reserved_floor",
                  "process_set_market_fees","process_restart_asset0","require_squads_vault","load_coin_sink",
                  "validate_coin_sink_configuration","validate_clean_owner_token_account","process_init_book",
                  "process_set_reserve","process_set_coin_sink","process_set_bid_fee","process_place_bid",
                  "process_claim","process_cancel_bid","process_shutdown"):
            return partial("TwapWire")
    if crate == "twap":
        if path.endswith("percolator_v16.rs"):
            return model("V16")
        if path.endswith(("defaults.rs","math.rs")):
            return model("Twap")
        if path.endswith("twap_program.rs"):
            return model("BidBook","ReusableTwapProgram."+direct)
        if line <= 302 or 546 <= line < 890 or fn == "validate_fresh_bid":
            name = symbol.replace('RegisteredBid','Bid').split('::')[:-1] + [direct]
            return model("BidBook",".".join(name),"Part" if fn.startswith("derive_") else "Model")
        if "::" in symbol:
            group = symbol.split("::")[0]
            group = {"TwapBuyBurnSchedule":"Schedule","TwapBuyBurnState":"State","RegisteredBid":"Bid"}.get(group,group)
            if fn == "pending_coin_for_usdc":
                return model("Twap","Bid.new")
            return model("Twap",group+"."+camel(fn.removesuffix("_with_buy_burn_bps")))
        if fn == "top_bid_indices":
            return model("Twap","Bid.topBidIndices")
        if fn == "rankable_bid":
            return partial("Twap","Bid.rankable")
        if fn in ("compare_fraction","compare_bid_quality","apply_reversal"):
            return model("Twap","Bid."+direct)
        if fn == "validate_twap_interval_count":
            return partial("Twap","Schedule.newInterval")
        if fn == "validate_surplus_buy_burn_bps":
            return partial("Twap","Market0Insurance.new")
        if fn == "require_nonzero":
            return partial("BidBook","nonzero")
    return "Missing", "—"

# Integration coverage is independent of comparing Rust outputs.
RUNTIME = {
    "subledger": ("subledger", {"process_set_vote_lock", "process_assert_no_principal", "process_assert_principal"}),
    "market-controller": ("market", {"process_init_market"}),
    "twap-program": ("twap", {"process_reconfigure", "process_set_reserved_floor",
                             "process_set_reserve", "process_set_bid_fee"}),
}
INSURANCE_RUNTIME = {
    "process_init_insurance_pool": "InsuranceSetup",
    "process_accept_operator": "InsuranceSetup",
    "process_insurance_deposit": "InsurancePoolProgram",
    "process_insurance_withdraw": "InsurancePoolProgram",
    "process_insurance_withdraw_full": "InsurancePoolProgram",
    "process_insurance_withdraw_impl": "InsurancePoolProgram",
}

LEVELS = ("Compared", "Model", "Part", "Alternate", "Missing")


def generate(repo):
    rows = {crate: [] for crate in GAP}
    tests = ["source\tstart\tend\tsymbol"]
    errors = []
    for path, line, end, symbol, testing in source_functions(repo):
        crate = path.split("/")[0]
        if testing:
            tests.append(f"{path}\t{line}\t{end}\t{symbol}")
            continue
        try:
            level, reference = match(path, line, symbol)
        except ValueError as err:
            errors.append(f"{path}:{line} {symbol} {err}")
            continue
        loc = f"[`{symbol}`]({LINK}{path}#L{line}-L{end})"
        program, handlers = RUNTIME.get(crate, ("", set()))
        if symbol in handlers:
            reference += (f" · [sBPF](../DecisionGov/{program.title()}Program.lean)"
                          f" · [test](../results/{program}-sbf.txt)")
            if program == "market":
                reference += " · [v16](../results/market-v16.txt)"
        if crate == "subledger" and symbol in INSURANCE_RUNTIME:
            reference += (f" · [sBPF](../DecisionGov/{INSURANCE_RUNTIME[symbol]}.lean)"
                          " · [test](../results/insurance-v16.txt)")
            if INSURANCE_RUNTIME[symbol] == "InsurancePoolProgram":
                reference += " · [loss and yield](../results/insurance-loss.txt)"
        if crate == "distribution":
            runtime = {
                "init_config": "Create", "create_proposal": "Create",
                "append_entries": "Allocation", "seal_winner": "Allocation",
                "claim": "Payout", "burn_unclaimed": "Payout",
            }.get(symbol)
            base = "../dispatch/DecisionGov/Distribution"
            if runtime:
                reference += (f" · [sBPF]({base}/Impl/{runtime}.lean)"
                              f" · [promises]({base}/Audit/{runtime}.lean)"
                              f" · [proofs]({base}/Proofs/{runtime}.lean)"
                              " · [test](../results/distribution-lifecycle.txt)")
            elif symbol == "process_instruction":
                reference += f" · [sBPF]({base}/Program.lean)"
            elif symbol == "create_pda_robust":
                reference += " · [sBPF](../dispatch/DecisionGov/GenesisCommon.lean)"
            elif symbol in ("config_seed_version", "invoke_config_signed", "token_balance",
                            "validate_recipient_token_destination"):
                reference += f" · [sBPF]({base}/Impl/Payout.lean)"
        if crate == "genesis-vote":
            runtime = {
                "validate_config_identity": "GenesisVote", "assert_executed": "GenesisVote",
                "assert_bootstrap_ended": "GenesisVote", "process_instruction": "GenesisVoteDispatch",
                "init_config": "GenesisCreate", "register_proposal": "GenesisCreate",
                "vote": "GenesisBallot", "retract_legacy_vote": "GenesisBallot",
                "trigger": "GenesisTrigger", "retire_terminal_ballot": "GenesisRetire",
                "create_pda": "GenesisCommon",
            }.get(symbol)
            if runtime:
                suite = "assertions" if runtime == "GenesisVote" else "lifecycle"
                reference += (f" · [sBPF](../dispatch/DecisionGov/{runtime}.lean)"
                              f" · [test](../results/genesis-{suite}.txt)")
        if crate == "subledger" and symbol == "process_handoff_to_twap":
            reference += " · [sBPF](../DecisionGov/InsuranceCustody.lean) · [test](../results/insurance-custody.txt)"
        if crate == "twap-program" and symbol in ("process_accept_from_subledger",
                                                  "process_accept_custody", "process_return_to_subledger"):
            reference += " · [sBPF](../DecisionGov/TwapProgram.lean) · [test](../results/insurance-custody.txt)"
        if crate == "twap-program" and symbol in ("process_init_config", "validate_metadao_squads_control"):
            reference += " · [sBPF](../DecisionGov/TwapProgram.lean) · [test](../results/twap-authorities.txt)"
        if crate == "twap-program" and symbol == "process_init_book":
            reference += " · [sBPF](../DecisionGov/TwapProgram.lean) · [test](../results/twap-book-init.txt)"
        if crate == "twap-program" and symbol in ("process_set_economics", "process_set_coin_sink",
                                                  "load_coin_sink", "validate_coin_sink_configuration"):
            reference += " · [sBPF](../DecisionGov/TwapProgram.lean) · [test](../results/twap-policy.txt)"
        rows[crate].append((level, f"| {loc} | {path.split('/', 1)[1]} L{line} | {level} | {reference} |"))
    if errors:
        raise ValueError("\n" + "\n".join(errors))
    total = sum(len(entries) for entries in rows.values())
    if (total, len(tests)-1) != (431, 1021):
        raise ValueError("The pinned source inventory changed")
    yield "port/tests.tsv", "\n".join(tests) + "\n"
    summary = [
        "# Rust to Lean function inventory",
        "",
        f"Reference [aeyakovenko/percolator-meta at `{PIN[:12]}`](https://github.com/aeyakovenko/percolator-meta/tree/{PIN}).",
        f"The {total} functions outside tests include private helpers, methods, nested functions and declarations. "
        "The [separate list](port/tests.tsv) contains 1,021 functions in tests, including helpers. "
        "The parser reads tracked Rust sources before macro expansion. It separates test directories, "
        "`#[test]` and `#[cfg(test)]` subtrees. It does not evaluate feature flags.",
        "",
        "Each crate links to a row for every function with its original source and a Lean counterpart where available. "
        "Rows measure different kinds of evidence. Adding them together would overstate functional parity.",
        "",
        "- **Compared** means the [differential runner](scripts/differential.py) executes the pinned Rust function and "
        "checks the Lean result on finite inputs. The [output](results/differential.txt) counts rows, not proofs. "
        "The harness supplies type aliases, constants, a minimal error type and stand-ins for keys, account metadata and instructions. "
        "Private helpers count when exercised through the compared operations. Address fixtures use Solana "
        "derivations indexed by the program and ordered seeds. Checks compare success or rejection "
        "and returned values. The accounting reader cases additionally match read error categories. "
        "This does not establish equivalence for all inputs.",
        "- **Model** maps to a Lean calculation, codec, state transition or instruction plan. "
        "Runtime facts such as address derivation may come from the caller. These mappings still need cross-checks against Rust.",
        "- **Part** covers a subset of the function. See the crate notes for missing account checks, side effects or runtime integration.",
        "- **Alternate** uses a different account format or lifecycle for a related operation.",
        "- **Missing** has no reviewed counterpart in this inventory.",
        "",
        "| Crate | Source functions | Compared | Model | Part | Alternate | Missing |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    totals = Counter()
    for crate, entries in rows.items():
        counts = Counter(level for level, _ in entries)
        totals.update(counts)
        display = " | ".join(str(counts[k]) for k in LEVELS)
        summary.append(f"| [{crate}](port/{crate}.md) | {len(entries)} | {display} |")
        page = [f"# {crate}", "", "[Inventory and definitions](../PORTING.md)", "", GAP[crate], ""]
        if entries:
            page += ["| Rust symbol | File | Evidence | Lean counterpart |", "|---|---|---|---|"]
            page += [entry for _, entry in entries]
        else:
            page.append("Only [test functions and helpers](tests.tsv) occur in this crate.")
        yield f"port/{crate}.md", "\n".join(page) + "\n"
    if totals["Compared"] != sum(len(fs) for fs in COMPARE.values()):
        raise ValueError("Every differential target must map to exactly one source row")
    summary += [
        f"| **Total** | **{total}** | " + " | ".join(str(totals[k]) for k in LEVELS) + " |",
        "",
        "See the [signed instruction inventory](RUNTIME_COVERAGE.md) for executable coverage. "
        "Rows with sBPF and test links have a compiled handler exercised in a signed local LiteSVM bank. "
        "Market initialization uses a recording callee and a [separate Rust v16 comparison](RUNTIME.md#v16-market-initialization). "
        "The setter and lock tests use initialized "
        "fixture accounts. These tests do not establish equivalence with the Rust programs.",
        "",
        "## Integration boundary",
        "",
        "The [typed governance entrypoint](dispatch/Percolator/GovernanceModule.lean) targets the separate "
        "[Percolator Lean consumer](INTEGRATION.md). It produces or vetoes GVRP receipts for Incentives. "
        "That test does not count as a port of the Rust genesis ballot, custody or TWAP programs.",
        "",
        "## Reproduce",
        "",
        "Run after `node scripts/test.mjs`. The reader tests require 64-bit Rust and Cargo. "
        "Cargo fetches the pinned Percolator engine and locked dependencies on the first run.",
        "",
        "With the [pinned tools and checkouts](.github/workflows/verify.yml) and the Lean modules built, run",
        "",
        "```sh",
        "python -Bs scripts/parity.py build/original --check",
        "python -Bs scripts/differential.py build/original",
        "```",
        "",
        "To review a new mapping, edit `scripts/parity.py` and regenerate without `--check`. "
        "CI validates the source pin, inventory, unique Lean targets, line links and generated files. "
        "Mappings are reviewed by hand. A name match alone cannot verify behavior.",
    ]
    yield "PORTING.md", "\n".join(summary) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("repo", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, data in generate(args.repo.resolve()):
        path = ROOT / name
        if args.check:
            if not path.exists() or path.read_text(encoding="utf-8") != data:
                raise SystemExit(f"Refresh {name} with scripts/parity.py")
        else:
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(data, encoding="utf-8", newline="\n")
        if name == "PORTING.md":
            print(next(line for line in data.splitlines() if line.startswith("| **Total")))


if __name__ == "__main__":
    main()
