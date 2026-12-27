"""Compile selected unmodified Rust functions from the pinned sources and compare Lean stdout."""
from difflib import unified_diff
import os
import re
from pathlib import Path
from subprocess import check_output, run
import sys

from bid_fixture import build_bid_reference
from controller_fixture import build_controller_reference
from parity import (PIN, ROOT, COMPARE, V16_COMPARE, ACCOUNT_READERS, SURPLUS_COMPARE, BID_COMPARE,
                    CONTROLLER_COMPARE, REWARD_COMPARE, GENESIS_COMPARE, DISTRIBUTION_COMPARE,
                    TWAP_PROGRAM_COMPARE, source_functions)

repo = Path(sys.argv[1]).resolve()
wanted = {
    'market-controller/src/lib.rs': ['admin_tag_allowed'],
    'percolator-accounting/src/lib.rs': sorted(COMPARE['percolator-accounting'] - ACCOUNT_READERS),
    'genesis-vote/src/lib.rs': ['vote_weight'],
    'distribution/src/lib.rs': ['entry_offset'],
    'setup/src/lib.rs': ['raw_supply'],
    'subledger/src/lib.rs': sorted(COMPARE["subledger"]),
    'twap-program/src/lib.rs': sorted(COMPARE["twap-program"] - TWAP_PROGRAM_COMPARE),
    'residual-distributor/src/lib.rs': ['points_to_amount', 'trader_live_cap', 'floor_log2'],
    'twap/src/math.rs': ['floor_log2', 'log_time_weight', 'mul_div_floor'],
    'twap/src/surplus.rs': sorted(SURPLUS_COMPARE),
}
# Additional host drivers use separate type namespaces for each Rust crate.
extra = {
    'distribution/src/lib.rs': DISTRIBUTION_COMPARE,
    'genesis-vote/src/lib.rs': GENESIS_COMPARE,
    'residual-distributor/src/lib.rs': REWARD_COMPARE,
    'twap-program/src/lib.rs': TWAP_PROGRAM_COMPARE,
}
parts = {}
external = set()
v16_symbols = set()
reader_symbols = set()
for path, start, end, name, testing in source_functions(repo):
    crate = path.split('/')[0]
    if not testing and ((crate == 'twap' and name in BID_COMPARE) or
                        (crate == 'market-controller' and name in CONTROLLER_COMPARE) or
                        (crate == 'setup' and name != 'raw_supply')):
        external.add((crate, name))
    if not testing and path == 'twap/src/percolator_v16.rs':
        v16_symbols.add(name)
    if not testing and path == 'percolator-accounting/src/lib.rs' and name not in wanted[path]:
        reader_symbols.add(name)
    if testing or (name not in wanted.get(path, ()) and name not in extra.get(path, ())):
        continue
    lines = (repo/path).read_text(encoding='utf-8').splitlines()
    body = '\n'.join(lines[start-1:end])
    parts[path, name] = body

if set(parts) != {(path, fn) for group in (wanted, extra) for path, fs in group.items() for fn in fs}:
    raise ValueError("Rust reference function missing")
if v16_symbols != V16_COMPARE:
    raise ValueError("Unexpected v16 instruction builder inventory")
if reader_symbols != ACCOUNT_READERS:
    raise ValueError("Unexpected v16 accounting reader inventory")
compared = {(path.split('/')[0], fn) for path, fn in parts} | {('twap', fn) for fn in v16_symbols}
compared |= {('percolator-accounting', fn) for fn in reader_symbols}
compared |= external
if compared != {(c, fn) for c, names in COMPARE.items() for fn in names}:
    raise ValueError("Reference list disagrees with the inventory")

# Compile the selected function bodies in isolation with the pinned integer
# constants. Compare error vs success, not specific ProgramError discriminants.
sublib = (repo/'subledger/src/lib.rs').read_text(encoding="utf8")
constants = re.findall(r"^const (?:POOL_SIZE\w*|POSITION_SIZE\w*|POLICY_PRINCIPAL|POLICY_WITH_SURPLUS|U40_MAX|SHARE_GENERATION_BITS|SHARE_GENERATION_MASK|VIRTUAL_SHARE_SCALE_LIMIT|VIRTUAL_SHARES): [^;]+;", sublib, re.MULTILINE)
constants += re.findall(r'^(?:pub )?const (?:POOL_DISC|POSITION_DISC|OWN_VAULT_\w+|POOL_SHARE_GENERATION_OFF|'
                        r'POS_TERMINAL_RETURN(?:ED|_SLOT)_OFF|DOMAIN_BACKING): .*?;$', sublib, re.MULTILINE)


def rust_type(src, name):
    """Keep the pinned fields for the native state codecs and debit planner."""
    match = re.search(r"^(?:pub )?(?:struct|enum) " + name + r" \{.*?^\}", src, re.M | re.S)
    if not match:
        raise ValueError("Rust type missing: " + name)
    return match.group()


def methods(path, names):
    for name in names:
        body = parts[path, name]
        if '::' in name:
            body = 'impl ' + name.split('::')[0] + ' {\n' + body + '\n}'
        yield body


accounting = (repo/'percolator-accounting/src/lib.rs').read_text(encoding='utf8')
types = '\n'.join(rust_type(sublib, t) for t in ('Pool', 'Position', 'PoolSeedVersion', 'PoolSeedBytes'))
account_types = '\n'.join('#[allow(dead_code)]\n#[derive(Debug, Clone, Copy)]\n' + rust_type(accounting, t)
                          for t in ('ReadError', 'InsuranceDomainBalance', 'InsuranceAssetBalance',
                                    'InsuranceWithdrawalPlan'))
preamble = "\n".join(constants) + """
use std::cmp::{min, Ordering};
#[derive(Debug, Clone, Copy)]
enum SurplusError { InvalidBid, ArithmeticOverflow, InvalidAmount, InsufficientInsuranceSurplus,
                    InvalidBidder, BidOverfilled, TooManyBids, TwapPolicyMismatch, InvalidTwapWindow }
fn order(result:Result<Ordering,SurplusError>) -> String {
    result.map_or("-".to_string(),|v|format!("{:?}",v))
}
type Amount = u128;
type Slot = u64;
const PROPOSAL_HEADER: usize = 104;
const ENTRY_SIZE: usize = 40;
#[derive(Debug)]
enum ProgramError { InvalidAccountData, InvalidInstructionData, InvalidArgument, ArithmeticOverflow }
type ProgramResult = Result<(),ProgramError>;
fn pair<T:std::fmt::Display>(x:Option<(T,T)>) -> String {
    x.map_or("-".to_string(),|(a,b)|format!("{},{}",a,b))
}
fn opt64(x:Option<u64>) -> String { opt(x.map(u128::from)) }
"""
for path, names in wanted.items():
    code = '\n'.join(parts[path, name] for name in names)
    if path == 'percolator-accounting/src/lib.rs':
        code = ('mod percolator_accounting {\n' + account_types + '\n' + code + '\n}\n'
                'use percolator_accounting::{balanced_insurance_domains, InsuranceWithdrawalPlan};')
    if path == 'subledger/src/lib.rs':
        items = [types, *methods(path, names)]
        items.append((ROOT/'scripts/insurance_reference.rs').read_text(encoding='utf8'))
        code = '\n'.join(items)
    if path == 'twap/src/surplus.rs':
        original = (repo/path).read_text(encoding='utf8')
        items = re.findall(r'^pub const (?:MARKET_0_SURPLUS_BUY_BURN_BPS|BPS_DENOMINATOR|'
                           r'TARGET_SLOTS_PER_SECOND|TWAP_INTERVAL_\w+|MAX_TWAP_\w+): .*?;$',
                           original, re.M)
        for name in ('Market0Surplus', 'Market0Insurance', 'RegisteredBid', 'RankableBid',
                     'TwapBuyBurnSchedule', 'TwapBuyBurnState', 'BuyBurnExecution', 'BuyBurnFill',
                     'PlannedBuyBurn', 'PlannedBidUpdate'):
            derive = 'Default' if name in ('BuyBurnExecution', 'PlannedBuyBurn') else 'Clone, Copy'
            # Keep these types local to the harness, like the stand-in Pubkey.
            fields = rust_type(original, name).removeprefix('pub ')
            items.append(f'#[derive({derive})]\n' + fields)
        items.extend(methods(path, names))
        items.append((ROOT/'scripts/surplus_reference.rs').read_text(encoding='utf8'))
        code = '\n'.join(items)
    if path == 'twap/src/math.rs':
        code = 'mod twap { use super::{Amount,Slot};\n' + code + '\n}'
    if path == 'twap-program/src/lib.rs':
        code = 'mod auction { use super::{opt,pair,ProgramError};\n' + code + """
const BOOK_HEADER:usize = 300;
const SLOT_SIZE:usize = 178;
struct Pubkey([u8;32]);
impl Pubkey { fn new_from_array(data:[u8;32]) -> Self { Self(data) } }
pub fn book_tests() {
    let mut bytes = vec![0x5a; BOOK_HEADER+32*SLOT_SIZE];
    for i in 0..32 {
        let off = slot_off(i);
        for v in [0u128,1,255,u64::MAX as u128,1<<64,1<<127,u128::MAX] {
            book_wr_u128(&mut bytes,off+98,v);
            let key = book_rd_key(&bytes,off+96).0;
            println!("{} {} {} {} {}",off,book_rd_u128(&bytes,off+98),book_rd_u64(&bytes,off+106),
                super::opt64(as_u64(v).ok()),key.iter().map(|b|b.to_string()).collect::<Vec<_>>().join(","));
        }
    }
    for a in [1u64,2,3,7,123456789,1<<62,u64::MAX] {
        for b in [1u64,2,3,7,1<<63,u64::MAX] {
            println!("{}",gcd_u64(a,b));
        }
    }
}
pub fn emit(t:u128,b:u128,d:u128) {
    let x=b as u64 as u128;
    let y=d as u64 as u128;
    println!("{:?} {:?} {} {}",cmp_bid(t,x,y,t),cmp_rate(t,b,d,t),
             pair(Some(wide_product(b,d))),opt(mul_div_floor(t,b,d).ok()));
}
}
"""
    preamble += code + '\n'
source = preamble + """
fn opt(x: Option<u128>) -> String { x.map_or("-".to_string(), |v|v.to_string()) }
fn main() {
    insurance_tests();
    surplus_tests();
    auction::book_tests();
    for t in 0..=255 { println!("{}", admin_tag_allowed(t)); }
    for n in 0..=300 {
        println!("{} {}",supported_pool_size(n),supported_position_size(n));
    }
    for a in [0u64,1,2,19,20,(1<<20)-1,1<<20,1<<39,(1<<40)-1,1<<40,u64::MAX] {
        let mut bytes = [0;5];
        let ok = encode_u40(a,&mut bytes).is_ok();
        let encoded = bytes.iter().map(|v|v.to_string()).collect::<Vec<_>>().join(",");
        println!("{} {} {} {} {}",ok,encoded,decode_u40(&bytes),pair(share_generation_parts(a).ok()),
                 opt(insurance_virtual_shares(a).ok()));
        for b in [0u128,1,3,1<<19,1<<20,1<<63,1<<64,1<<127,u128::MAX] {
            let s=b as u64;
            let t=a as u128;
            let v=if s==0{0}else{1_000_000};
            println!("{} {} {} {} {}",opt64(encode_share_generation(a,s).ok()),
                opt(mint_shares(a,b,s).ok()),opt(mint_shares_with_virtual_offset(a,b,s,v).ok()),
                opt64(redeem_shares(t,s,b).ok()),opt64(redeem_shares_with_virtual_offset(t,s,b,v).ok()));
            println!("{} {} {} {}",opt(rate_safe_pool_share_burn(t,s,a,b).ok()),
                opt(rate_safe_pool_share_burn_with_virtual_offset(t,s,a,b,v).ok()),
                require_bounded_share_rounding(a,t,b,s).is_ok(),
                require_bounded_share_rounding_with_virtual_offset(a,t,b,s,v).is_ok());
            for pol in [0,1] {
                println!("{} {}",opt64(payout(pol,s,a,s/2).ok()),
                         opt(pool_total_shares_after_exit(pol,a,s,b,t).ok()));
            }
            for d in [0u128,1,2,37,1<<63,1<<127,u128::MAX] {
                let carry=if d==0{None}else{Some(add_mod(t%d,b%d,d))};
                println!("{} {} {} {} {}",pair(carry),opt64(mul_div_floor(a,s,d as u64)),
                    pair(wide_mul_div_rem(t,b,d)),opt(wide_mul_div_floor(t,b,d)),opt(wide_mul_div_ceil(t,b,d)));
                auction::emit(t,b,d);
                let left = RankableBid{index:0,remaining_coin:t,remaining_usdc:b};
                let right = RankableBid{index:1,remaining_coin:d,remaining_usdc:t};
                let reversed = apply_reversal(left.index.cmp(&right.index), b%2==0);
                println!("{:?} {} {}",reversed,order(compare_fraction(t,b,d,t)),
                         order(compare_bid_quality(left,right)));
            }
        }
    }
    let values = [0,1,2,3,7,8,9999,10000,42_000_000,1<<63,u64::MAX];
    for a in values {
        println!("{} {} {} {}", vote_weight(a),entry_offset(a as u32),floor_log2(a),twap::floor_log2(a));
        for d in 0..=19 {
            if a.checked_mul(10u64.pow(d)).is_some() { println!("{}",raw_supply(a,d as u8)); }
        }
        for b in [0,1,3,10000,u64::MAX as u128,1<<127,u128::MAX] {
            let [long,short]=balanced_insurance_domains(b);
            println!("{} {} {}", long, short, opt(twap::log_time_weight(a,b)));
            for c in [0,1,2,10000,1<<127,u128::MAX] {
                println!("{} {} {}",points_to_amount(a,b,c),trader_live_cap(b,c,a as u128,b/2),
                    opt(twap::mul_div_floor(a as u128,b,c)));
            }
        }
    }
}
"""
out = ROOT/'build'/'differential'
out.mkdir(exist_ok=True, parents=True)
rs = out/'reference.rs'
rs.write_text(source, encoding='utf-8')


def compare(reference, lean_script, *, cargo=False):
    if cargo:
        command = ['cargo', 'run', '--quiet', '--locked', '--manifest-path', str(reference)]
    else:
        binary = out/(reference.stem + ('.exe' if os.name == 'nt' else ''))
        run(['rustc', '--edition=2021', '-C', 'overflow-checks=yes', str(reference), '-o', str(binary)],
            env={**os.environ, 'TWAP_SRC': str(repo/'twap/src')}, check=True)
        command = [str(binary)]
    rust = check_output(command, cwd=ROOT, text=True).splitlines()
    report = run(['lean', '-DwarningAsError=true', '--run', 'scripts/'+lean_script], cwd=ROOT,
                 env={**os.environ, 'LEAN_PATH': str(ROOT/'build/test')}, text=True, capture_output=True)
    if report.returncode:
        raise SystemExit((report.stdout+report.stderr)[-2400:])
    lean = report.stdout.splitlines()
    if not rust or rust != lean:
        raise SystemExit('\n'.join(list(unified_diff(rust, lean, reference.name, lean_script))[:24]))
    return len(rust)


def crate_cases(crate, stem, lean_module, types, *, derives=(), prelude=()):
    """Keep the original constants, fields and selected function bodies together."""
    path = crate + '/src/lib.rs'
    src = (repo/path).read_text(encoding='utf8')
    kinds = r'u\d+|usize|\[u8; 8\]'
    visibility = r'(?:pub )?'
    if crate == 'twap-program':
        # Public v16 offsets depend on the engine, outside the local book functions.
        visibility = ''
        kinds += r'|&\[u8\]|BookLayout'
    constants = re.findall(rf'^{visibility}const \w+: (?:{kinds}) =[^;]+;', src, re.M)
    fields = [('#[derive(Clone, Copy)]\n' if t in derives else '') + rust_type(src, t) for t in types]
    names = COMPARE[crate] if crate == 'twap-program' else extra[path]
    items = ['#![allow(dead_code)]', *constants, *fields, *prelude, *methods(path, sorted(names)),
             (ROOT/'scripts'/(stem+'_reference.rs')).read_text(encoding='utf8')]
    driver = out/(stem+'_reference.rs')
    driver.write_text('\n'.join(items), encoding='utf8')
    return compare(driver, lean_module + 'Differential.lean')


def setup_cases():
    project = out/'setup'
    project.mkdir(exist_ok=True)
    manifest = project/'Cargo.toml'
    manifest.write_bytes((ROOT/'scripts/setup_reference.toml').read_bytes())
    (project/'Cargo.lock').write_bytes((ROOT/'scripts/setup_reference.lock').read_bytes())
    (project/'main.rs').write_bytes((repo/'setup/src/lib.rs').read_bytes() + b'\n' +
                                    (ROOT/'scripts/setup_reference.rs').read_bytes())
    return compare(manifest, 'SetupDifferential.lean', cargo=True)


def account_readers():
    # Use the original accounting module verbatim, including private readers.
    # Only the wrapper's PORTFOLIO_ID_OFF requires a local constant adapter.
    project = out/'accounting'
    project.mkdir(exist_ok=True)
    dependency = re.search(r'^percolator = .*$', (repo/'Cargo.toml').read_text(encoding='utf8'), re.M)
    manifest = project/'Cargo.toml'
    manifest.write_text("""[package]
name = "accounting-reference"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "accounting-reference"
path = "main.rs"
[dependencies]
""" + dependency.group() + "\n[workspace]\n[profile.dev]\nincremental = false\n", encoding='utf8')
    (project/'Cargo.lock').write_bytes((ROOT/'scripts/accounting_reference.lock').read_bytes())
    driver = (ROOT/'scripts/accounting_reference.rs').read_text(encoding='utf8')
    (project/'main.rs').write_text(accounting + '\n' + driver, encoding='utf8')
    return compare(manifest, 'AccountingDifferential.lean', cargo=True)


rows = compare(rs, 'Differential.lean')
# Pin the fixture sizes so deleting the same group in both drivers still fails.
# Accounts and seeds, domain planning, and generation updates respectively.
insurance_rows = 203 + 14 * (7 + 9 * 9) + 10 * 7 * (7 + 10)
# Surplus snapshots, event updates, schedules, bid quotes and sequential fills.
surplus_rows = 7 * (7 + 5 * 9) + 3 * 8 + 11 * 8 + 5 * (1 + 3 * 2 * 9)
if rows != 4021 + insurance_rows + surplus_rows:
    raise SystemExit(f'Unexpected differential fixture count {rows}')
v16_rows = compare(ROOT/'scripts/v16_reference.rs', 'V16Differential.lean')
if v16_rows != 9 * 31:
    raise SystemExit('Unexpected v16 output count')
reader_rows = account_readers()
if reader_rows != 691:
    raise SystemExit(f'Unexpected accounting output count {reader_rows}')
groups = [
    ('TWAP bids and configuration', len(BID_COMPARE), 704,
     compare(build_bid_reference(repo, out), 'BidDifferential.lean')),
    ('reward accounts, points and archives', len(REWARD_COMPARE), 2321,
     crate_cases('residual-distributor', 'reward', 'Reward', ['Config', 'Stake', 'PortfolioArchive'],
                 derives=['PortfolioArchive'], prelude=['mod percolator_accounting {\n' +
                 rust_type(accounting, 'PortfolioRewardSnapshot') + '\n}'])),
    ('Genesis Vote records and schedules', len(GENESIS_COMPARE), 3346,
     crate_cases('genesis-vote', 'genesis', 'Genesis', ['Config', 'Ballot', 'ProposalVote'])),
    ('distribution accounts and seeds', len(DISTRIBUTION_COMPARE), 668,
     crate_cases('distribution', 'distribution', 'Distribution', ['Config', 'ProposalHeader'])),
    ('controller addresses, admin and custody', len(CONTROLLER_COMPARE), 2151,
     compare(build_controller_reference(repo, out, CONTROLLER_COMPARE), 'ControllerDifferential.lean')),
    ('TWAP configuration, book layouts and executable pairs', len(TWAP_PROGRAM_COMPARE), 4829,
     crate_cases('twap-program', 'twap_program', 'TwapProgram',
                 ['Config', 'BookHeader', 'BookLayout', 'IntervalFraction'], derives=['BookLayout'])),
    ('fixed-supply mint instruction plans', 3, 130, setup_cases()),
]
for label, _, expected, actual in groups:
    if actual != expected:
        raise SystemExit(f'{label}: expected {expected} rows, got {actual}')
print(f"PASS  {len(v16_symbols)} v16 functions in {v16_rows} rows including keys, flags and instruction bytes")
print(f"PASS  {len(reader_symbols)} v16 readers in {reader_rows} rows including balances, custody keys and read errors")
print(f"PASS  {len(SURPLUS_COMPARE) - 3} additional TWAP functions in {surplus_rows} rows including losses, floor recovery and burns")
for label, count, _, actual in groups:
    print(f'PASS  {count} additional functions in {actual} rows covering {label}')
total_rows = rows + v16_rows + reader_rows + sum(g[3] for g in groups)
print(f"PASS  {len(compared)} Rust functions from {PIN}, {total_rows} matching output rows")
