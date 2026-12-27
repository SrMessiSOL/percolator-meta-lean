//! Host comparisons for the TWAP library. The real PDA answers are keyed by
//! the program id and raw seeds independently assembled by Rust and Lean.
#![allow(dead_code, unused_imports)]
extern crate self as solana_program;
type Amount = u128;
type Slot = u64;
use std::collections::HashMap;
use std::sync::OnceLock;
use pubkey::Pubkey;
use surplus::*;
use twap_program::ReusableTwapProgram;

fn csv(bytes: &[u8]) -> String {
    bytes.iter().map(u8::to_string).collect::<Vec<_>>().join(",")
}

pub mod pubkey {
    use super::{csv, HashMap, OnceLock};

    #[derive(Copy, Clone, Default, Debug, Eq, PartialEq)]
    pub struct Pubkey(pub [u8; 32]);
    impl AsRef<[u8]> for Pubkey {
        fn as_ref(&self) -> &[u8] { &self.0 }
    }
    impl std::str::FromStr for Pubkey {
        type Err = ();
        fn from_str(s: &str) -> Result<Self, ()> {
            assert_eq!(s, crate::surplus::ASSOCIATED_TOKEN_PROGRAM_ID);
            Ok(Pubkey([ATA_KEY_BYTES]))
        }
    }
    impl Pubkey {
        pub fn find_program_address(seeds: &[&[u8]], pid: &Pubkey) -> (Self, u8) {
            static ANSWERS: OnceLock<HashMap<&str, (Pubkey, u8)>> = OnceLock::new();
            let table = ANSWERS.get_or_init(|| {
                include_str!("bid_addresses.tsv").lines().map(|line| {
                    let mut fields = line.split('\t');
                    let query = fields.next().unwrap();
                    let data: Vec<u8> = fields.next().unwrap().split(',').map(|s|s.parse().unwrap()).collect();
                    (query, (Pubkey(data.try_into().unwrap()), fields.next().unwrap().parse().unwrap()))
                }).collect()
            });
            let query = std::iter::once(pid.as_ref()).chain(seeds.iter().copied())
                .map(csv).collect::<Vec<_>>().join(";");
            table[query.as_str()]
        }
    }
}

pub mod instruction {
    use super::Pubkey;
    #[derive(Clone, Debug, PartialEq)]
    pub struct AccountMeta { pub pubkey: Pubkey, pub is_signer: bool, pub is_writable: bool }
    impl AccountMeta {
        pub fn new(pubkey: Pubkey, is_signer: bool) -> Self {
            Self { pubkey, is_signer, is_writable: true }
        }
        pub fn new_readonly(pubkey: Pubkey, is_signer: bool) -> Self {
            Self { pubkey, is_signer, is_writable: false }
        }
    }
    #[derive(Clone, Debug, PartialEq)]
    pub struct Instruction {
        pub program_id: Pubkey,
        pub accounts: Vec<AccountMeta>,
        pub data: Vec<u8>,
    }
}

mod defaults { include!(concat!(env!("TWAP_SRC"), "/defaults.rs")); }
mod percolator_v16 { include!(concat!(env!("TWAP_SRC"), "/percolator_v16.rs")); }
mod surplus {
    include!("bid_surplus.rs");

    pub fn inspect(b: &BidBook, bidder: Pubkey, current: Option<BidRefundAtaSnapshot>) -> String {
        let weak = b.weakest_active_bid().unwrap().map(|(i, _)| i);
        let active = b.active_bid_index_for(bidder).unwrap();
        let slot = b.reusable_slot(current).ok().map(|r| super::opt(r, super::placement));
        format!("{} {} {}", super::opt(weak, super::number), super::opt(active, super::number),
                super::opt(slot, |v| v))
    }
}
mod twap_program { include!(concat!(env!("TWAP_SRC"), "/twap_program.rs")); }

fn k(i: u8) -> Pubkey {
    let mut key = Pubkey::default();
    key.0[0] = i;
    key
}

// Lossless short spelling of the small, zero-extended fixture keys.
fn p(key: Pubkey) -> String {
    if key == k(key.0[0]) { key.0[0].to_string() } else { csv(key.as_ref()) }
}
fn opt<T>(x: Option<T>, f: impl FnOnce(T) -> String) -> String {
    x.map_or_else(|| "-".to_string(), f)
}
fn number(i: usize) -> String { i.to_string() }
fn keys(keys: &[Pubkey]) -> String { keys.iter().copied().map(p).collect::<Vec<_>>().join("/") }
fn chain(c: TwapAuthorityChain) -> String {
    format!("{}/{}/{}", keys(&[c.metadao_futarchy, c.squads, c.twap_program, c.market, c.twap_pda]),
        c.bump, c.pda_bump_seed()[0])
}
fn accounts(w: TwapWithdrawAccounts) -> String {
    keys(&[w.percolator_program, w.market, w.twap_pda_collateral_token, w.market_vault_token,
           w.percolator_vault_authority, w.token_program])
}
fn config(c: TwapProgramConfig) -> String {
    format!("{} {} {} {} {}", chain(c.authority_chain), p(c.controller), c.market_0_domain,
        c.surplus_buy_burn_bps, accounts(c.withdraw_accounts))
}
fn schedule(s: TwapBuyBurnSchedule) -> String {
    format!("{}/{}/{}/{}/{}/{}", s.start_slot, s.end_slot, s.total_budget, s.interval_slots,
        s.interval_count, s.surplus_buy_burn_bps)
}
fn program(t: ReusableTwapProgram) -> String {
    format!("{} {} {} {}", config(t.config), schedule(t.state.schedule), t.pulled_from_insurance(),
        t.burned_coin_atoms())
}
fn bid(b: RegisteredBid) -> String {
    format!("{}/{}/{}/{}/{}", p(b.bidder), b.coin_atoms, b.usdc_atoms, b.filled_usdc_atoms, b.burned_coin_atoms)
}
fn execution(e: PermissionlessBuyBurnExecution) -> String {
    let ix = opt(e.withdraw_ix, |ix| {
        let mut raw = ix.program_id.0.to_vec();
        for a in ix.accounts {
            raw.extend_from_slice(a.pubkey.as_ref());
            raw.push(a.is_signer as u8);
            raw.push(a.is_writable as u8);
        }
        raw.extend_from_slice(&ix.data);
        csv(&raw)
    });
    let fills = e.buy_burn.fills.iter().map(|f| format!("{}/{}/{}",p(f.bidder),f.usdc_atoms,f.coin_atoms))
        .collect::<Vec<_>>().join(";");
    format!("{} {} {} {} {} {} [{}]", p(e.caller), p(e.insurance_operator_pda), e.domain,
        ix, e.buy_burn.pulled_from_insurance, e.buy_burn.burned_coin_atoms, fills)
}
fn authority_tests() {
    let pair = defaults::default_market_0_pair();
    let risk = defaults::default_market_risk_config();
    println!("{} {} {} {} {} {}", pair.base, pair.quote, risk.max_leverage, risk.initial_margin_bps,
        risk.max_accrual_dt_slots, p(associated_token_program_id()));
    for i in 0..=4 {
        let mut ids = [k(1),k(2),k(3),k(4)];
        if i != 0 { ids[i-1] = k(0); }
        let [a,b,c,d] = ids;
        println!("chain {}", opt(TwapAuthorityChain::new(a,b,c,d).ok(),chain));
    }
    let a = TwapAuthorityChain::new(k(1),k(2),k(3),k(4)).unwrap();
    let w = TwapWithdrawAccounts { percolator_program:k(5),market:k(4),twap_pda_collateral_token:k(6),
        market_vault_token:k(7),percolator_vault_authority:k(9),token_program:k(8) };
    let c = TwapProgramConfig::initialize(a,k(2),1,w).unwrap();
    for i in 0..=8 {
        let mut u = w;
        match i {
            1 => u.percolator_program = k(0),
            2 => u.market = k(0),
            3 => u.twap_pda_collateral_token = k(0),
            4 => u.market_vault_token = k(0),
            5 => u.percolator_vault_authority = k(0),
            6 => u.token_program = k(0),
            7 => u.market = k(12),
            8 => u.token_program = k(12),
            _ => (),
        }
        println!("withdraw {} {} {}",u.validate_for_market(k(4)).is_ok(),
            opt(TwapProgramConfig::initialize(a,k(2),1,u).ok(),config),
            opt(c.percolator_withdraw_accounts(u).ok(),|x|keys(&[x.program,x.authority,x.market,
                x.destination_token,x.vault_token,x.vault_authority,x.token_program])));
    }
    for caller in [k(0), k(2), k(9)] {
        for domain in [0,1,2,255] {
            let mut changed = c;
            let ok = changed.reconfigure_domain(caller,domain).is_ok();
            println!("domain {} {}",ok,config(changed));
            for bps in [0,1,8000,10000,10001,u16::MAX] {
                let created = TwapProgramConfig::initialize_with_buy_burn_bps(a,caller,domain,bps,w);
                println!("init {}", opt(created.ok(),config));
            }
        }
        for bps in [0,1,8000,10000,10001,u16::MAX] {
            let mut changed = c;
            let ok = changed.reconfigure_surplus_buy_burn_bps(caller,bps).is_ok();
            println!("bps {} {}",ok,config(changed));
        }
    }
    let mut pool = Market0Insurance::new(12000,12000).unwrap();
    pool.record_profit(70000).unwrap();
    for start in [0,1,100,u64::MAX-TWAP_TOTAL_SLOTS,u64::MAX-TWAP_TOTAL_SLOTS+1,u64::MAX] {
        println!("schedule {} {}",opt(c.market_0_default_schedule(start,pool).ok(),schedule),
            opt(ReusableTwapProgram::initialize_market_0_default(c,start,pool).ok(),program));
    }
    let mut s = c.market_0_default_schedule(100,pool).unwrap();
    for bps in [0,1,8000,10000] {
        s.surplus_buy_burn_bps = bps;
        println!("reuse {}",opt(ReusableTwapProgram::initialize_with_schedule(c,s).ok(),program));
    }
    let initial = ReusableTwapProgram::initialize_market_0_default(c,100,pool).unwrap();
    for caller in [k(2),k(9)] {
        for next in [k(0),k(3),k(26)] {
            for market in [k(4),k(5)] {
                let mut t = initial.clone();
                t.state.pulled_from_insurance = 47;
                t.state.burned_coin_atoms = 12;
                let v = TwapWithdrawAccounts{market,market_vault_token:k(13),..w};
                let rot = t.rotate_twap_program(caller,next,v);
                println!("rotate {} {}",opt(rot.ok(), |x|keys(&[x.market,x.old_twap_program,x.old_twap_pda,
                    x.new_twap_program,x.new_twap_pda])),program(t));
            }
        }
    }
    for domain in [0,1] {
        for ledger in [None,Some(k(11))] {
            for mode in 0..=4 {
                let mut t = initial.clone();
                t.config.reconfigure_domain(k(2),domain).unwrap();
                let mut insurance = pool;
                let mut bids = [RegisteredBid::new(k(16),700,300).unwrap(),
                                RegisteredBid::new(k(17),100000,60000).unwrap()];
                let mut request = PermissionlessBuyBurnRequest{caller:k(12),slot:0,withdraw_accounts:w,insurance_ledger:ledger};
                match mode {
                    1 => request.caller = k(0),
                    2 => request.withdraw_accounts.token_program = k(9),
                    3 => insurance.surplus_buy_burn_bps = 1,
                    4 => t.state.schedule.surplus_buy_burn_bps = 1,
                    _ => (),
                }
                for slot in [0,100,699,700,701,1300,90100,90100,u64::MAX] {
                    request.slot = slot;
                    let e = t.accept_bids_permissionlessly(request,&mut insurance,&mut bids);
                    println!("fill {} {} {} {} {} {} {} {}", opt(e.ok(), execution),program(t.clone()),
                        insurance.insurance_balance,insurance.reserved_principal,insurance.retained_surplus_floor,
                        insurance.surplus_buy_burn_bps,bid(bids[0]),bid(bids[1]));
                }
            }
        }
    }
}

fn snapshot(a: BidRefundAtaSnapshot) -> String {
    format!("{}/{}/{}/{}/{}", keys(&[a.address,a.account_owner,a.token_owner,a.mint]),
        opt(a.close_authority,p),opt(a.delegate,p),a.is_initialized,a.is_frozen)
}
fn ata(i: u8) -> BidRefundAtaSnapshot {
    BidRefundAtaSnapshot::valid_for(k(i),k(7),k(8),k(3)).unwrap()
}
fn book(b: BidBook) -> String {
    let slots = b.bids.iter().enumerate().filter_map(|(i,e)| e.map(|v|
        format!("{}:{}:{}",i,bid(v.bid),snapshot(v.refund_ata)))).collect::<Vec<_>>().join(";");
    format!("{} [{}]",keys(&[b.coin_mint,b.token_program,b.twap_program]),slots)
}
fn placement(r: BidPlacement) -> String {
    format!("{} {}",r.index,opt(r.evicted,|v|format!("{}/{}/{}/{}/{}",p(v.bidder),opt(v.refund_ata,p),
        v.refunded_coin_atoms,v.burned_coin_atoms,v.unfilled_usdc_atoms)))
}
fn invalid_ata(x: BidRefundAtaSnapshot, i: u8) -> BidRefundAtaSnapshot {
    let mut a = x;
    match i {
        1 => a.address = k(0),
        2 => a.account_owner = k(0),
        3 => a.token_owner = k(0),
        4 => a.mint = k(0),
        5 => a.address = k(12),
        6 => a.account_owner = k(12),
        7 => a.token_owner = k(12),
        8 => a.mint = k(12),
        9 => a.close_authority = Some(a.token_owner),
        10 => a.close_authority = Some(k(12)),
        11 => a.delegate = Some(a.token_owner),
        12 => a.is_initialized = false,
        13 => a.is_frozen = true,
        _ => (),
    }
    a
}
fn book_tests() {
    for (who,mint,token,pid) in [(16,7,8,3),(0,7,8,3),(16,0,8,3),(16,7,0,3),(16,7,8,0)] {
        println!("new {} {}",opt(BidBook::new(k(mint),k(token),k(pid)).ok(),book),
            opt(BidRefundAtaSnapshot::valid_for(k(who),k(mint),k(token),k(pid)).ok(),snapshot));
    }
    let empty = BidBook::new(k(7),k(8),k(3)).unwrap();
    let fresh = RegisteredBid::new(k(16),100,100).unwrap();
    let mut held = empty;
    held.bids[0] = Some(RegisteredBid{burned_coin_atoms:13,filled_usdc_atoms:17,..fresh}.with_refund_ata(ata(16)));
    for i in 0..14 {
        let refund = invalid_ata(ata(16),i);
        println!("ata {} {}",snapshot(refund),refund.validate(k(16),k(7),k(8),k(3)).is_ok());
        for caller in [k(0),k(16),k(17)] {
            let mut b = empty;
            let placed = b.place_bid(fresh,caller,refund,None);
            println!("place {} {}",opt(placed.ok(),placement),book(b));
            let mut b = held;
            let withdrawn = b.withdraw_bid(k(16),caller,refund);
            println!("withdraw {} {} {}",opt(withdrawn.ok(),|r|format!("{}/{}/{}/{}",
                p(r.bidder),p(r.escrow_ata),r.withdrawn_coin_atoms,r.unfilled_usdc_atoms)),
                opt(b.close_bid_escrow(k(16),caller).ok(),p),book(b));
        }
    }
    for id in 16..=81 {
        let owner = derive_bid_escrow_pda(k(id),k(3));
        let address = derive_associated_token_address(owner,k(7),k(8));
        println!("pda {} {} {}",p(owner),p(address),snapshot(ata(id)));
    }
    for (coin,usdc,filled,burned) in [(0,1,0,0),(1,0,0,0),(2,2,1,0),(2,2,0,1),
        (1,u128::MAX,0,0),(u128::MAX,1,0,0),(u128::MAX,2,0,0)] {
        let mut b = empty;
        let candidate = RegisteredBid { bidder:k(16),coin_atoms:coin,usdc_atoms:usdc,filled_usdc_atoms:filled,burned_coin_atoms:burned };
        let placed = b.place_bid(candidate,k(16),ata(16),None);
        println!("bounds {} {}",opt(placed.ok(),placement),book(b));
    }
    // Tied weakest entries are at indices 4 and 60. Compare the selected
    // slot, return value and every account field on success or rejection.
    let mut full = empty;
    for i in 0..64 {
        let id = i+16;
        let price = if i==4 || i==60 {100} else {200+i as u128};
        let x = RegisteredBid::new(k(id),price,100).unwrap();
        let placement_result = full.place_bid(x,k(id),ata(id),None).unwrap();
        println!("insert {} {}",placement(placement_result),inspect(&full,k(id),None));
    }
    println!("full {}",book(full));
    for mode in 0..=5 {
        let mut base = full;
        let oldest = &mut base.bids[4].as_mut().unwrap().bid;
        match mode {
            1 => oldest.burned_coin_atoms = 100,
            2 => oldest.filled_usdc_atoms = 100,
            3 => oldest.burned_coin_atoms = 101,
            4 => oldest.filled_usdc_atoms = 101,
            5 => {oldest.filled_usdc_atoms = 20; oldest.burned_coin_atoms = 42;}
            _ => (),
        }
        for current in [None,Some(ata(20)),Some(ata(21)),Some(invalid_ata(ata(20),13))] {
            println!("inspect {}",inspect(&base,k(80),current));
            for (id,amount) in [(16,300),(80,1),(80,100),(80,101),(80,300)] {
                let mut b = base;
                let x = RegisteredBid::new(k(id),amount,100).unwrap();
                let result = b.place_bid(x,k(id),ata(id),current);
                let changed = b.bids.iter().zip(base.bids.iter()).enumerate().filter_map(|(i,(a,prev))|
                    if a == prev {None} else {Some(format!("{}:{}", i,opt(*a,|v|format!("{}:{}",bid(v.bid),snapshot(v.refund_ata)))))})
                    .collect::<Vec<_>>().join(";");
                println!("evict {} [{}]",opt(result.ok(),placement),changed);
            }
        }
    }
}

fn main() {
    authority_tests();
    book_tests();
}
