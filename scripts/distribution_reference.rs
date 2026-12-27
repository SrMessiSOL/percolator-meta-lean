// differential.py supplies the pinned distribution account layouts, constants,
// instruction readers, seed functions and account methods unmodified.
#[derive(Default, PartialEq)]
struct Pubkey([u8; 32]);
impl Pubkey {
    fn new_from_array(value: [u8; 32]) -> Self { Self(value) }
}
impl AsRef<[u8]> for Pubkey {
    fn as_ref(&self) -> &[u8] { &self.0 }
}
enum ProgramError { InvalidAccountData, InvalidInstructionData }
fn bytes(d: &[u8]) -> String { d.iter().map(u8::to_string).collect::<Vec<_>>().join(",") }
fn parts(d: &[&[u8]]) -> String { d.iter().map(|s| bytes(s)).collect::<Vec<_>>().join("/") }
fn pattern(n: usize) -> Vec<u8> { (0..n).map(|i| (i * 113 + 7) as u8).collect() }

fn config(d: &[u8]) -> String {
    let Ok(c) = Config::deserialize(d) else { return "-".into() };
    let mut encoded = [165; CONFIG_SIZE];
    c.serialize(&mut encoded);
    format!("{} {} {} {} {} {} {} {} {} {}", bytes(c.coin_mint.as_ref()), bytes(c.vault.as_ref()),
        bytes(c.authority.as_ref()), c.claim_window_slots, c.total_supply, bytes(c.sealed_proposal.as_ref()),
        c.seal_slot, c.bump, c.is_sealed(), bytes(&encoded))
}

fn header(d: &[u8]) -> String {
    let Ok(h) = ProposalHeader::deserialize(d) else { return "-".into() };
    let mut encoded = [165; PROPOSAL_HEADER];
    h.serialize(&mut encoded);
    format!("{} {} {} {} {} {} {} {}", bytes(h.config.as_ref()), h.proposal_id,
        bytes(h.creator.as_ref()), h.capacity, h.entry_count, h.total_amount, h.sealed as u8, bytes(&encoded))
}

fn main() {
    let mut c = pattern(172);
    c[..8].copy_from_slice(&CONFIG_DISC);
    let mut h = pattern(144);
    h[..8].copy_from_slice(&PROPOSAL_DISC);
    h[96] = 0;
    for n in 0..=c.len() { println!("config {n} {}", config(&c[..n])); }
    for n in 0..=h.len() { println!("header {n} {}", header(&h[..n])); }
    for off in 0..8 {
        c[off] ^= 1;
        h[off] ^= 1;
        println!("tag {off} {} {}", config(&c), header(&h));
        c[off] ^= 1;
        h[off] ^= 1;
    }
    for flag in 0..=255 {
        h[96] = flag;
        println!("sealed {flag} {}", header(&h));
    }
    c[120..152].fill(0);
    println!("empty {}", config(&c));
    for off in 120..152 {
        c[off] = 1;
        println!("nonzero {off} {}", config(&c));
        c[off] = 0;
    }
    for v in [0, 1, 127, 255] {
        let mut c = [v; CONFIG_SIZE];
        c[..8].copy_from_slice(&CONFIG_DISC);
        let mut h = [v; PROPOSAL_HEADER];
        h[..8].copy_from_slice(&PROPOSAL_DISC);
        h[96] = v % 2;
        println!("fields {v} {} {}", config(&c), header(&h));
        let mint = Pubkey([v; 32]);
        let authority = Pubkey([v ^ 85; 32]);
        for id in [0, 1, 1_000_000, 1 << 32, 1 << 63, u64::MAX] {
            println!("seeds {v} {id} {} {}", parts(&config_seeds(&mint, &authority, &id.to_le_bytes())),
                parts(&proposal_seeds(&authority, &id.to_le_bytes())));
        }
    }
    let data = pattern(24);
    for n in 0..=data.len() {
        let mut d = &data[..n];
        let a = take_u32(&mut d).map_or("-".into(), |v| v.to_string());
        let mut e = &data[..n];
        let b = take_u64(&mut e).map_or("-".into(), |v| v.to_string());
        println!("take {n} {a}:{} {b}:{}", bytes(d), bytes(e));
    }
}
