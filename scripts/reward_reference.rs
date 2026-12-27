// differential.py supplies unmodified residual-distributor functions, layouts,
// offsets and the portfolio snapshot type from the pinned Rust checkout.
#[derive(Clone, Copy, Eq, PartialEq, Default)]
struct Pubkey([u8; 32]);
impl Pubkey {
    fn new_from_array(b: [u8; 32]) -> Self { Self(b) }
    fn to_bytes(self) -> [u8; 32] { self.0 }
}
impl AsRef<[u8]> for Pubkey {
    fn as_ref(&self) -> &[u8] { &self.0 }
}
#[derive(Debug)]
pub enum ProgramError { InvalidAccountData, InvalidInstructionData, ArithmeticOverflow, AccountDataTooSmall }
type ProgramResult = Result<(), ProgramError>;
use percolator_accounting::PortfolioRewardSnapshot as Live;

fn opt<T: ToString>(x: Option<T>) -> String { x.map_or("-".into(), |a| a.to_string()) }
fn bytes(b: &[u8]) -> String { b.iter().map(u8::to_string).collect::<Vec<_>>().join(",") }
fn key(n: u8) -> Pubkey { Pubkey([n; 32]) }
fn pattern(n: usize) -> Vec<u8> { (0..n).map(|i| (i * 37 + 19) as u8).collect() }
fn seeds(parts: &[&[u8]]) -> String { parts.iter().map(|s| bytes(s)).collect::<Vec<_>>().join("/") }

fn counters() {
    let values = [0, 1, 2, 3, 4, 1u128 << 64, 1 << 127, u128::MAX - 1, u128::MAX];
    for a in values {
        for b in values {
            for c in values {
                let mut total = a;
                let replaced = replace_cohort_points(&mut total, b, c).ok().map(|_| total);
                println!("points {a} {b} {c} {} {} {} {} {} {} {}", opt(replaced),
                    opt(cap_residual_points(a, b, c).ok()), residual_counter(COHORT_LP, a, b, c),
                    residual_counter(COHORT_TRADER, a, b, c), funding_payer_counter(a, b),
                    capital_points(a, false), capital_points(a, true));
            }
        }
    }
}

fn readers() {
    let p = pattern(310);
    for i in 0..=310 {
        let d = &p[..i];
        let f = read_portfolio_funding_flow(d).ok().map(|(l,r,s,t)| format!("{l},{r},{s},{t}"));
        let r = read_portfolio_residual(d).ok().map(|(a,b,c)| format!("{a},{b},{c}"));
        println!("portfolio {i} {} {} {}", opt(read_u128(d, 7).ok()), opt(r), opt(f));
    }
    for i in 0..=40 {
        let mut d = &p[..i];
        let a = take_u16(&mut d).ok();
        let mut e = &p[..i];
        let b = take_u64(&mut e).ok();
        let mut f = &p[..i];
        let c = take_pubkey(&mut f).ok().map(|k| bytes(k.as_ref()));
        println!("take {i} {}:{} {}:{} {}:{}", opt(a), bytes(d), opt(b), bytes(e), opt(c), bytes(f));
    }
    for n in [0, 1, 127, 255] {
        let keys = [key(n), key(n ^ 1), key(n ^ 2)];
        for c in 0..=4 {
            let family = stake_family(c).unwrap();
            println!("seeds {n} {c} {} {} {}", family, seeds(&config_seeds(&keys[0])),
                seeds(&stake_seeds(&keys[0], &keys[1], &keys[2], &[family])));
        }
    }
    for withdrawn in [0, 1, 2] {
        for terminal in [0, 1, 2] {
            for (principal, returned, slot) in [(0u64,0u64,0u64), (0,9,0), (0,7,1),
                                                (0,u64::MAX,(1<<40)-1), (17,5,6), (u64::MAX,0,7)] {
                let mut d = pattern(108);
                d[..8].copy_from_slice(&SUB_POSITION_DISC);
                d[72..80].copy_from_slice(&principal.to_le_bytes());
                d[80..88].copy_from_slice(&returned.to_le_bytes());
                d[88] = withdrawn;
                d[98] = terminal;
                d[99..104].copy_from_slice(&slot.to_le_bytes()[..5]);
                for i in [0, 79, 88, 89, 96, 97, 98, 99, 103, 104, 108, 107] {
                    if i == 107 { d[0] = 0; }
                    let s = &d[..i];
                    let amt = read_subledger_principal(s).ok().map(|(a,b)| format!("{a},{b}"));
                    let snap = read_terminal_return_snapshot(s).ok().map(|v| match v {
                        None => "none".into(), Some((a,b)) => format!("{a},{}", opt(b))
                    });
                    println!("position {i} {withdrawn} {terminal} {principal} {returned} {slot} {} {} {} {}",
                        validate_subledger_position(s).is_ok(), opt(amt), opt(snap), opt(read_subledger_start_slot(s).ok()));
                }
            }
        }
    }
}

fn configs() {
    let mut d = pattern(1453);
    d[..8].copy_from_slice(&CONFIG_DISC);
    d[466] = 3;
    d[871] = 0;
    d[872] = 1;
    for i in [0, 8, 822, 823, 824, 1448, 1449, 1453] {
        let result = Config::deserialize(&d[..i]).ok().map(|c| {
            let mut out = vec![165; i];
            c.serialize(&mut out);
            let mut upgraded = vec![0; CONFIG_SIZE];
            c.serialize(&mut upgraded);
            format!("{} {}", bytes(&out), bytes(&upgraded))
        });
        println!("config {i} {}", opt(result));
    }
    for (off, val) in [(0, 0), (466, 9), (466, 10), (466, 255), (871, 1), (871, 2), (872, 0), (872, 2)] {
        let mut bad = d.clone();
        bad[off] = val;
        println!("config-field {off} {val} {}", Config::deserialize(&bad).is_ok());
    }
    let mut bad = d.clone();
    bad[871] = 1;
    bad[872] = 0;
    println!("legacy-variable {}", Config::deserialize(&bad).is_ok());
    bad[872] = 1;
    bad[823..855].fill(0);
    println!("zero-authority {}", Config::deserialize(&bad).is_ok());

    let mut c = Config::deserialize(&d).unwrap();
    c.market_group = key(1);
    c.subledger_pool = key(11);
    c.backing_pool = key(21);
    c.extra_markets = (2..=10).map(key).collect();
    c.extra_markets[2] = key(0);
    c.extra_insurance_pools = (12..=20).map(key).collect();
    c.extra_backing_pools = (22..=30).map(key).collect();
    for count in [0, 1, 3, 9] {
        c.extra_market_count = count;
        for n in 0..=31 {
            let k = key(n);
            println!("allowed {count} {n} {} {} {} {} {}", c.market_allowed(&k), opt(c.market_index(&k)),
                c.pool_allowed(0, &k), c.pool_allowed(1, &k), c.pool_allowed(2, &k));
        }
        for i in 0..=9 {
            println!("market {count} {i} {}", opt(c.market_at(i).map(|v| bytes(v.as_ref()))));
        }
    }
    for (ins, backing, lp, funding) in [(0,0,0,0), (1,2,3333,111), (5000,1000,3000,1000),
                                         (10000,0,0,0), (5000,5000,5000,5000)] {
        c.insurance_bps = ins;
        c.backing_bps = backing;
        c.lp_bps = lp;
        c.funding_payer_bps = funding;
        for supply in [0, 1, 9999, 10000, 10001, u64::MAX] {
            c.total_supply = supply;
            for i in 0..=4 {
                println!("supply {ins} {backing} {lp} {funding} {supply} {i} {} {}", c.trader_bps(), c.cohort_supply(i));
            }
        }
    }
    for i in [0,1,2,3,4,5,255] {
        let mut c = Config::deserialize(&d).unwrap();
        let prev = *c.cohort_points_mut(i);
        *c.cohort_points_mut(i) = u128::MAX;
        let mut out = vec![165; d.len()];
        c.serialize(&mut out);
        println!("lens {i} {prev} {} {}", c.frozen_cohort_points(i), bytes(&out));
    }
}

fn stakes() {
    let mut d = pattern(225);
    d[..8].copy_from_slice(&STAKE_DISC);
    for i in [0, 8, 210, 211, 212, 213, 219, 220, 225, 224] {
        let mut raw = d[..i].to_vec();
        match i {
            211 => raw[210] = 0,
            212 => raw[210] = 1,
            224 => raw[0] = 0,
            _ => {}
        }
        let result = Stake::deserialize(&raw).ok().map(|s| {
            let mut out = vec![165; i];
            s.serialize(&mut out);
            let mut upgraded = [0; STAKE_SIZE];
            s.serialize(&mut upgraded);
            format!("{} {} {} {} {} {}", bytes(s.owner.as_ref()), s.claimed, s.portfolio_market_index,
                s.portfolio_id, bytes(&out), bytes(&upgraded))
        });
        println!("stake {i} {}", opt(result));
    }
    for i in [0, 1, 8, 39, 193] { println!("pk {i} {}", bytes(pk(&d, i).as_ref())); }
}

fn archive_bytes(a: &PortfolioArchive) -> String {
    let mut out = [0; PORTFOLIO_ARCHIVE_SIZE];
    a.serialize(&mut out);
    bytes(&out)
}

fn snapshot(s: Live) -> String {
    format!("{}:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}", bytes(&s.market_group), bytes(&s.portfolio), bytes(&s.owner),
        s.portfolio_id, s.residual_crystallized_loss, s.residual_spent_principal, s.residual_received,
        s.funding_long_paid, s.funding_long_received, s.funding_short_paid, s.funding_short_received)
}

fn archives() {
    let mut d = pattern(265);
    d[..8].copy_from_slice(&PORTFOLIO_ARCHIVE_DISC);
    for i in [0, 8, 136, 263, 264, 265] {
        println!("archive {i} {}", opt(PortfolioArchive::deserialize(&d[..i]).ok().as_ref().map(archive_bytes)));
    }
    d[0] = 0;
    println!("archive-tag {}", PortfolioArchive::deserialize(&d[..264]).is_ok());
    let blank = PortfolioArchive::empty(key(1), key(2), key(3), key(4));
    println!("blank {}", archive_bytes(&blank));
    for i in 0..=4 {
        let k = |j| if i == j { key(42) } else { key(j) };
        println!("identity {i} {}", blank.validate_identity(&k(1), &k(2), &k(3), &k(4)).is_ok());
    }
    let live = Live { market_group:key(2).0, owner:key(3).0, portfolio:key(4).0, portfolio_id:5,
        residual_crystallized_loss:1, residual_spent_principal:2, residual_received:3,
        funding_long_paid:4, funding_long_received:5, funding_short_paid:6, funding_short_received:7 };
    let mut prior = blank;
    prior.add_live(&live).unwrap();
    for generation in [0,1,u64::MAX] {
        let mut a = if generation == 0 { blank } else { prior };
        a.generation = generation;
        println!("archived {generation} {}", snapshot(a.totals_with_live(None).unwrap()));
        for id in [0,1,4,5,6,u64::MAX] {
            for mode in 0..=10 {
                let mut s = Live { portfolio_id:id, ..live };
                match mode {
                    1 => s.market_group = key(9).0, 2 => s.owner = key(9).0, 3 => s.portfolio = key(9).0,
                    4 => s.residual_crystallized_loss = u128::MAX, 5 => s.residual_spent_principal = u128::MAX,
                    6 => s.residual_received = u128::MAX, 7 => s.funding_long_paid = u128::MAX,
                    8 => s.funding_long_received = u128::MAX, 9 => s.funding_short_paid = u128::MAX,
                    10 => s.funding_short_received = u128::MAX, _ => {}
                }
                let mut dest = a;
                let updated = dest.add_live(&s).ok().map(|_| archive_bytes(&dest));
                let totals = a.totals_with_live(Some(&s)).ok().map(snapshot);
                println!("merge {generation} {id} {mode} {} {}", opt(updated), opt(totals));
            }
        }
    }
}

fn main() {
    counters();
    readers();
    configs();
    stakes();
    archives();
}
