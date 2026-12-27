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
COMPARE = {
    "market-controller": {"admin_tag_allowed"},
    "subledger": {
        "supported_pool_size", "supported_position_size", "add_mod", "mint_shares",
        "mint_shares_with_virtual_offset", "redeem_shares", "redeem_shares_with_virtual_offset",
        "rate_safe_pool_share_burn", "rate_safe_pool_share_burn_with_virtual_offset",
        "pool_total_shares_after_exit", "require_bounded_share_rounding",
        "require_bounded_share_rounding_with_virtual_offset", "wide_mul_div_rem",
        "wide_mul_div_floor", "wide_mul_div_ceil", "mul_div_floor", "decode_u40", "encode_u40",
        "share_generation_parts", "encode_share_generation", "insurance_virtual_shares", "payout",
    },
    "twap-program": {"cmp_bid", "cmp_rate", "wide_product", "mul_div_floor"},
    "percolator-accounting": {"balanced_insurance_domains"},
    "genesis-vote": {"vote_weight"},
    "distribution": {"entry_offset"},
    "setup": {"raw_supply"},
    "residual-distributor": {"points_to_amount", "trader_live_cap", "floor_log2"},
    "twap": {"floor_log2", "log_time_weight", "mul_div_floor",
             "apply_reversal", "compare_fraction", "compare_bid_quality"},
}
GAP = {
    "distribution": "Create and authenticate the original PDAs and run the Rust-layout SPL instructions.",
    "genesis-vote": "Connect ballot and proposal accounts to the original subledger and distribution CPIs.",
    "market-controller": "Implement the authority CPIs, custody handoffs, owner-specific returns and retirement.",
    "percolator-accounting": "Bind layout parameters to the pinned external engine and authenticate owners. The reader receives offsets, scale and account identity from the caller.",
    "residual-distributor": "Bind counters to live or archived portfolios and implement reward custody and claims.",
    "setup": "Run the Lean-generated initialization plan against a bank and compare instruction bytes.",
    "sim": "Replay the original farm scenarios against the same market and token accounts.",
    "subledger": "Bind account versions, authorized signatures and the real per-domain debit and top-up operations.",
    "twap": "Check PDA derivations, instruction bytes and bid transitions against the pinned client.",
    "twap-program": "Implement the on-chain book, escrow and buy/burn CPIs, shutdown and legacy exits.",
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
        if fn in COMPARE.get(crate, set()):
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
        if fn == "process_proxy_admin":
            return partial("Controller")
        if fn == "controller_bump":
            return partial("Controller","controllerBound")
    if crate == "residual-distributor":
        if fn in ("points_to_amount","replace_cohort_points","cap_residual_points","trader_live_cap",
                  "capital_points","residual_counter","funding_payer_counter","floor_log2","trader_bps",
                  "cohort_supply"):
            return model("Rewards")
        if fn in ("cohort_points_mut","frozen_cohort_points"):
            return partial("Rewards","cohortPoints")
        if fn == "stake_family":
            return model("Rewards","family")
        if fn in ("init_reward_epoch","register_start","crystallize","freeze","claim"):
            return partial("Rewards")
    if crate == "subledger":
        if fn in ("supported_pool_size", "supported_position_size", "add_mod", "mint_shares",
                  "mint_shares_with_virtual_offset", "redeem_shares", "redeem_shares_with_virtual_offset",
                  "rate_safe_pool_share_burn", "rate_safe_pool_share_burn_with_virtual_offset",
                  "pool_total_shares_after_exit", "require_bounded_share_rounding",
                  "require_bounded_share_rounding_with_virtual_offset"):
            return model("PoolMath")
        if fn in ("decode_u40","encode_u40","owner_claims_cleared","mul_div_floor",
                  "wide_mul_div_rem","wide_mul_div_floor","wide_mul_div_ceil","insurance_domain_balances",
                  "insurance_deposit_domain_delta","insurance_withdraw_domain_delta","insurance_withdrawal_plan",
                  "share_generation_parts","encode_share_generation","insurance_virtual_shares","payout"):
            return model("Subledger")
        if fn in ("begin_fully_impaired_recapitalization","rescale_insurance_shares",
                  "mint_insurance_shares_with_capacity","move_position_to_current_share_generation"):
            return partial("Subledger")
        if symbol in ("Position::serialize","Position::deserialize"):
            return partial("Subledger","encodePositionField" if fn == "serialize" else "decodePositionField")
        if fn == "process_insurance_withdraw_impl":
            return partial("Subledger","routeWithdrawal")
        if fn in ("process_insurance_deposit","process_insurance_withdraw_full"):
            return model("Insured","run","Alternate")
    if crate == "twap-program":
        if fn == "validate_metadao_squads_control":
            return model("Setup","validateMetadaoSquadsControl")
        if fn == "process_init_config":
            return partial("Setup","initAuthorityGate")
        if fn in ("cmp_bid","wide_product","cmp_rate","mul_div_floor","executable_integer_pair",
                  "simplest_interval_fraction","consider_larger_pair","max_executable_integer_pair"):
            return model("Auction")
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
                return partial("Twap","Bid.coinForFill")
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
        "The harness supplies type aliases, constants and a minimal error type. Checks compare success or rejection "
        "and returned values without distinguishing error codes. This does not establish equivalence for all inputs.",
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
    summary += [
        f"| **Total** | **{total}** | " + " | ".join(str(totals[k]) for k in LEVELS) + " |",
        "",
        "## Integration boundary",
        "",
        "The [governance entrypoint](Percolator/GovernanceModule.lean) targets the separate "
        "[Percolator Lean consumer](INTEGRATION.md). It produces or vetoes GVRP receipts for Incentives. "
        "That test does not count as a port of the Rust genesis ballot, custody or TWAP programs.",
        "",
        "## Reproduce",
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
