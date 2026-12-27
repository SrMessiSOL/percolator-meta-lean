// The pinned types, constants and methods come from genesis-vote/src/lib.rs.
// Keys in this host comparison are opaque bytes. The signed suite checks PDAs.
#[derive(Clone, Copy, Default, Eq, PartialEq)]
struct Pubkey([u8; 32]);
impl Pubkey {
    fn new_from_array(b: [u8; 32]) -> Self { Self(b) }
}
impl AsRef<[u8]> for Pubkey {
    fn as_ref(&self) -> &[u8] { &self.0 }
}
#[derive(Debug)]
enum ProgramError { InvalidAccountData, InvalidInstructionData, ArithmeticOverflow }

const VALUES: [u64; 8] = [0, 1, 2, 7, 1 << 63, u64::MAX - 2, u64::MAX - 1, u64::MAX];
fn opt<T: ToString>(x: Option<T>) -> String { x.map_or("-".into(), |a| a.to_string()) }
fn bytes(d: &[u8]) -> String { d.iter().map(u8::to_string).collect::<Vec<_>>().join(",") }
fn seeds(parts: &[&[u8]]) -> String { parts.iter().map(|s| bytes(s)).collect::<Vec<_>>().join("/") }
fn pattern(tag: [u8; 8], n: usize) -> Vec<u8> {
    let mut d: Vec<_> = (0..n).map(|i| (i * 37 + 19) as u8).collect();
    d[..8].copy_from_slice(&tag);
    d
}

fn schedule(d: &[u8]) {
    println!("schedule {}", opt(read_bootstrap_schedule(d).ok().map(|(x,y)| format!("{x},{y}"))));
}

fn seed_schedules() {
    for delay in VALUES {
        for start in VALUES {
            let first = Pubkey([delay as u8; 32]);
            let second = Pubkey([start as u8; 32]);
            let (d, s) = (delay.to_le_bytes(), start.to_le_bytes());
            println!("seeds {} {} {} {}", seeds(&config_seeds(&first, &second, &d, &s)),
                seeds(&ballot_seeds(&first, &second)), seeds(&sub_position_seeds(&first, &second)),
                seeds(&proposal_seeds(&first, &second)));
            schedule(&[d,s].concat());
        }
    }
    let extra = pattern(*b"schedule", 17);
    for n in 0..=17 { schedule(&extra[..n]); }
}

// Compare every decoded field and the bytes re-encoded into a dirty buffer.
fn codec(tag: [u8; 8], n: usize, d: &[u8]) {
    let mut out = vec![0xff; n];
    let fields = match tag {
        CONFIG_DISC => Config::deserialize(d).ok().map(|c| {
            c.serialize(&mut out);
            format!("{} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
                bytes(&c.coin_mint.0), bytes(&c.distribution_program.0), bytes(&c.distribution_config.0),
                bytes(&c.subledger_program.0), bytes(&c.subledger_pool.0), bytes(&c._reserved.0),
                c.total_voted_principal, c.total_cast_weight, c.outstanding_principal, c.bump,
                c.bootstrap_end_slot, c.bootstrap_delay_slots, c.bootstrap_start_slot,
                c.distribution_executed as u8, c.terminal_refunds_started as u8)
        }),
        BALLOT_DISC => Ballot::deserialize(d).ok().map(|b| {
            b.serialize(&mut out);
            format!("{} {} {} {} {} {}", bytes(&b.owner.0), bytes(&b.voted_proposal.0),
                b.voted_weight, b.voted_principal, b.vote_nonce, b.has_live_ballot())
        }),
        PROPOSAL_DISC => ProposalVote::deserialize(d).ok().map(|p| {
            p.serialize(&mut out);
            format!("{} {} {} {} {} {} {}", bytes(&p.config.0), bytes(&p.distribution_proposal.0),
                p.support_weight, p.support_principal, p.executed as u8,
                p.snapshot_entry_count, p.snapshot_total_amount)
        }),
        _ => unreachable!(),
    };
    println!("codec {n} {} {}", d.len(), opt(fields.map(|f| format!("{f} {}", bytes(&out)))));
}

fn config() -> Vec<u8> {
    let mut c = pattern(CONFIG_DISC, CONFIG_SIZE);
    c[257..259].fill(0);
    c
}

fn codecs() {
    let mut p = pattern(PROPOSAL_DISC, PROPOSAL_SIZE);
    p[96] = 1;
    for (tag, mut d) in [(CONFIG_DISC, config()), (BALLOT_DISC, pattern(BALLOT_DISC, BALLOT_SIZE)),
                         (PROPOSAL_DISC, p.clone())] {
        let n = d.len();
        d.push(0xff);
        for i in 0..=n+1 { codec(tag, n, &d[..i]); }
        for i in 0..8 {
            d[i] ^= 1;
            codec(tag, n, &d);
            d[i] ^= 1;
        }
    }
    let mut c = config();
    for flag in 0..=255 {
        p[96] = flag;
        codec(PROPOSAL_DISC, PROPOSAL_SIZE, &p);
        for other in [0,1,2,255] {
            c[257..259].copy_from_slice(&[flag, other]);
            codec(CONFIG_DISC, CONFIG_SIZE, &c);
        }
    }
    let mut b = pattern(BALLOT_DISC, BALLOT_SIZE);
    for i in 0..=32 {
        b[40..72].fill(0);
        if i < 32 { b[40+i] = 1; }
        codec(BALLOT_DISC, BALLOT_SIZE, &b);
    }
}

fn refund(pool: &[u8], cfg: &[u8]) {
    let slot = Config::deserialize(cfg).and_then(|c| terminal_refund_start_slot(pool, &c));
    println!("refund {}", opt(slot.ok()));
}

fn readers() {
    let mut pos = pattern(SUB_POSITION_DISC, 98);
    let k = Pubkey(pos[8..40].try_into().unwrap());
    let owner = Pubkey(pos[40..72].try_into().unwrap());
    let position = |d: &[u8]| println!("principal {}", opt(read_sub_position(d, &k, &owner).ok()));
    for n in 0..=pos.len() { position(&pos[..n]); }
    for i in 0..80 {
        pos[i] ^= 1;
        position(&pos);
        pos[i] ^= 1;
    }
    let mut pool = pattern(SUB_POOL_DISC, 273);
    let mut cfg = config();
    for start in VALUES {
        for delay in VALUES {
            let end = start.wrapping_add(delay);
            cfg[233..257].copy_from_slice(&[end, delay, start].map(u64::to_le_bytes).concat());
            for window in VALUES {
                let deadline = start.wrapping_add(window);
                let fields = [deadline, window, start, delay].map(u64::to_le_bytes);
                pool[240..272].copy_from_slice(&fields.concat());
                refund(&pool, &cfg);
            }
        }
    }
    cfg[233..257].copy_from_slice(&[127u64, 27, 100].map(u64::to_le_bytes).concat());
    pool[240..272].copy_from_slice(&[110u64, 10, 100, 27].map(u64::to_le_bytes).concat());
    let inspect = |d: &[u8]| {
        println!("outstanding {}", opt(read_sub_pool_outstanding(d).ok()));
        refund(d, &cfg);
    };
    for n in 0..=pool.len() { inspect(&pool[..n]); }
    for i in (0..8).chain(80..88).chain(240..272) {
        pool[i] ^= 1;
        inspect(&pool);
        pool[i] ^= 1;
    }
    for i in 233..259 {
        cfg[i] ^= 1;
        refund(&pool, &cfg);
        cfg[i] ^= 1;
    }
}

fn main() {
    seed_schedules();
    codecs();
    readers();
}
