// differential.py imports the pinned twap-program layouts, helpers and method
// bodies before this driver. Public bid legs are bounded to u64 in process_execute.
#[derive(Clone, Copy, PartialEq, Default)]
struct Pubkey([u8; 32]);
impl Pubkey {
    fn new_from_array(b: [u8; 32]) -> Self { Self(b) }
}
impl AsRef<[u8]> for Pubkey {
    fn as_ref(&self) -> &[u8] { &self.0 }
}
#[derive(Debug)]
enum ProgramError { InvalidAccountData, InvalidInstructionData, ArithmeticOverflow }
type ProgramResult = Result<(), ProgramError>;
fn bytes(d: &[u8]) -> String { d.iter().map(u8::to_string).collect::<Vec<_>>().join(",") }
fn seeds(parts: &[&[u8]]) -> String { parts.iter().map(|d| bytes(d)).collect::<Vec<_>>().join("/") }
fn pattern(n: usize) -> Vec<u8> { (0..n).map(|i| (i * 73 + 5) as u8).collect() }

fn authorities() {
    for i in [0, 1, 127, 255] {
        let keys = [Pubkey([i; 32]), Pubkey([i^1; 32]), Pubkey([i^2; 32]), Pubkey([i^3; 32])];
        println!("seeds {i} {} {}", seeds(&config_seeds(&keys[0], &keys[1], &keys[2], &keys[3])),
            seeds(&authority_seeds(&keys[0])));
    }
    for collector in [0, 1] {
        let member = if collector == 0 { 100 } else { 132 };
        let owner = Pubkey([41; 32]);
        let mut d = pattern(member + 38);
        d[..8].copy_from_slice(&SQUADS_MULTISIG_DISC);
        d[72..74].copy_from_slice(&1u16.to_le_bytes());
        d[94] = collector;
        d[member-4..member].copy_from_slice(&1u32.to_le_bytes());
        d[member..member+32].copy_from_slice(owner.as_ref());
        d[member+32] = 7;
        for n in 0..=d.len() {
            println!("squads {collector} {n} {}", validate_metadao_squads_control(&d[..n], &owner).is_ok());
        }
        for i in 0..d.len() {
            d[i] ^= 2;
            println!("member {collector} {i} {}", validate_metadao_squads_control(&d, &owner).is_ok());
            d[i] ^= 2;
        }
    }
}

fn serialized(c: &Config, n: usize) -> String {
    let mut into = vec![165; n];
    c.serialize(&mut into).map_or("-".to_string(), |_| bytes(&into))
}

fn config(d: &[u8]) -> String {
    let Ok(c) = Config::deserialize(d) else { return "-".into() };
    let keys = [c.coin_mint, c.market_slab, c.percolator_program, c.squads_multisig,
        c.metadao_futarchy, c.base_unit_savings_account, c.custody_pool];
    let fields = [c.surplus_buy_burn_bps as u128, c.market_0_domain as u128, c.config_bump as u128,
        c.authority_bump as u128, c.reserved_floor, c.base_unit_savings_bps as u128, c.buyback_bps as u128,
        c.custody_principal as u128, c.custody_mode as u128, c.rehandoff_pending as u128,
        c.buyback_remainder_bps as u128, c.external_surplus_remainder_bps as u128,
        c.auction_split_remainder_bps as u128];
    format!("{} {} {}", keys.iter().map(|k| bytes(k.as_ref())).collect::<Vec<_>>().join("/"),
        fields.iter().map(u128::to_string).collect::<Vec<_>>().join(","), serialized(&c, d.len()))
}

fn configs() {
    let mut d = pattern(277);
    d[..8].copy_from_slice(&CONFIG_DISC);
    d[265] = 1;
    d[266] = 1;
    for off in [225, 257, 267] { d[off..off+5].fill(0); }
    let mut c = Config::deserialize(&d).unwrap();
    for n in 0..=d.len() {
        let data = &d[..n];
        println!("size {n} {} {} {}", validate_exit_config(data).is_ok(), config(data), serialized(&c,n));
    }
    for (n, offset) in [(200,0), (232,225), (264,257), (272,267), (277,267)] {
        let mut data = d[..n].to_vec();
        data[0] ^= 1;
        println!("tag {n} {} {}", validate_exit_config(&data).is_ok(), config(&data));
        if n == 200 { continue; }
        data[0] ^= 1;
        for x in [0u64, 1, 9999, 10000, 12345678901, 999999999999, 1000000000000, (1<<40)-1] {
            data[offset..offset+5].copy_from_slice(&x.to_le_bytes()[..5]);
            println!("packed {n} {x} {} {}", validate_exit_config(&data).is_ok(), config(&data));
        }
        for (a,b,t) in [(9999,9999,9999), (10000,0,0), (0,10000,0), (0,0,10000)] {
            c.buyback_remainder_bps = a;
            c.external_surplus_remainder_bps = b;
            c.auction_split_remainder_bps = t;
            println!("digits {n} {a} {b} {t} {}", serialized(&c,n));
        }
    }
    for mode in [0,1,2,3,255] {
        for pending in [0,1,2,255] {
            d[265] = mode;
            d[266] = pending;
            println!("mode {mode} {pending} {}", config(&d));
        }
    }
}

fn show_header(h: BookHeader) -> String {
    let keys = [h.config,h.coin_mint,h.collateral_mint,h.coin_escrow,h.settlement_usd,h.coin_sink,h.holding];
    let fields = [h.reserve_num, h.reserve_den, h.round_length as u128, h.round_end as u128,
        h.bid_fee as u128, h.sink_cutoff_slot as u128, h.state as u128, h.sink_mode as u128,
        h.book_bump as u128, h.escrow_bump as u128];
    format!("{} {}", keys.iter().map(|k| bytes(k.as_ref())).collect::<Vec<_>>().join("/"),
        fields.iter().map(u128::to_string).collect::<Vec<_>>().join(","))
}

fn books() {
    let mut raw = pattern(BOOK_SIZE + 1);
    raw[..8].copy_from_slice(&BOOK_DISC);
    for layout in [CURRENT_BOOK_LAYOUT, LEGACY_PRE_CUTOFF_BOOK_LAYOUT, LEGACY_BID_FEE_BOOK_LAYOUT,
                   LEGACY_HOLDING_BOOK_LAYOUT, INITIAL_BOOK_LAYOUT] {
        let n = layout.size();
        for i in 0..MAX_BIDS {
            println!("layout {n} {i} {} {}", layout.slot_off(i), layout.has_cancel_clock());
        }
        for (size,valid) in [(n-1,true), (n,true), (n+1,true), (n,false)] {
            let mut data = raw[..size].to_vec();
            if !valid { data[0] ^= 1; }
            let direct = decode_book_header(&data,layout).map_or("-".into(),show_header);
            let current = load_book_header(&data).map_or("-".into(),show_header);
            let exit = load_exit_book_header(&data).map_or("-".into(),|(h,l)| format!("{} {}",l.size(),show_header(h)));
            println!("book {size} {valid} {direct} {current} {exit}");
        }
    }
}

type Pair = (u128,u128);
fn pair(p: Option<Pair>) -> String { p.map_or("none".into(), |(x,y)| format!("{x},{y}")) }
fn result(p: Result<Option<Pair>,ProgramError>) -> String { p.map_or("-".into(), pair) }
fn auction() {
    let pairs = [None, Some((0,0)), Some((1,2)), Some((2,1)), Some((2,2)), Some((u128::MAX,u128::MAX))];
    for p in pairs {
        for q in pairs {
            let mut best = p;
            consider_larger_pair(&mut best, q);
            println!("best {} {} {}", pair(p), pair(q), pair(best));
        }
    }
    let rates = [(0,1), (1,0), (1,1), (1,2), (1,3), (2,3), (3,2), (3,4), (5,7), (3,5), (6,8), (9,7),
        (22,7), (355,113), (987,1597), (12200160415121876738,7540113804746346429),
        (u64::MAX,u64::MAX-1), (u64::MAX-1,u64::MAX), (u64::MAX,1), (1,u64::MAX)];
    for (a,b) in rates {
        for (c,d) in rates {
            let fraction = simplest_interval_fraction(a,b,c,d).map_or("-".into(), |v|
                format!("{},{} {} {}",v.num,v.den,pair(v.left_parent),pair(v.right_parent)));
            println!("fraction {a} {b} {c} {d} {fraction}");
            // The program invokes the binary GCD helper only on positive legs.
            if a == 0 || b == 0 || c == 0 || d == 0 { continue; }
            for budget in [0,1,2,3,8,9,113,1597,u64::MAX as u128,u128::MAX] {
                let (mc,mu,bc,bu) = (a as u128,b as u128,c as u128,d as u128);
                let nominal = executable_integer_pair(budget,mc,mu,bc,bu);
                let largest = max_executable_integer_pair(budget,mc,mu,bc,bu,gcd_u64(c,d),gcd_u64(a,b));
                println!("pair {a} {b} {c} {d} {budget} {} {}",result(nominal),result(largest));
            }
        }
    }
}

fn main() {
    authorities();
    configs();
    books();
    auction();
}
