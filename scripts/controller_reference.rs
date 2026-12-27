//! Read-only snapshots for the market-controller host checks.
//! Solana address syscalls are exact lookups of independently assembled queries.
#![allow(dead_code, private_interfaces)]
use std::{collections::HashMap, sync::OnceLock};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Pubkey([u8;32]);
impl AsRef<[u8]> for Pubkey {
    fn as_ref(&self) -> &[u8] { &self.0 }
}
fn csv(raw: &[u8]) -> String {
    raw.iter().map(u8::to_string).collect::<Vec<_>>().join(",")
}
fn bytes(raw: &str) -> Vec<u8> {
    if raw == "-" { return vec![]; }
    raw.split(',').map(|s|s.parse().unwrap()).collect()
}
fn key(raw: &str) -> Pubkey { Pubkey(bytes(raw).try_into().unwrap()) }
fn seeds(parts: &[&[u8]]) -> String {
    parts.iter().map(|seed|csv(seed)).collect::<Vec<_>>().join(";")
}
fn lookup(kind: &str, pid: &Pubkey, parts: &[&[u8]]) -> (Pubkey,u8) {
    static TABLE: OnceLock<HashMap<&str,(Pubkey,u8)>> = OnceLock::new();
    let table = TABLE.get_or_init(|| include_str!("controller_addresses.tsv").lines().map(|line| {
        let fields: Vec<_> = line.split('\t').collect();
        (fields[0],(key(fields[1]),fields[2].parse().unwrap()))
    }).collect());
    table[format!("{kind};{};{}",csv(&pid.0),seeds(parts)).as_str()]
}
impl Pubkey {
    fn to_bytes(self) -> [u8;32] { self.0 }
    fn new_from_array(raw: [u8;32]) -> Self { Self(raw) }
    fn find_program_address(parts: &[&[u8]], pid: &Self) -> (Self,u8) {
        lookup("find",pid,parts)
    }
    fn create_program_address(parts: &[&[u8]], pid: &Self) -> Result<Self,ProgramError> {
        Ok(lookup("create",pid,parts).0)
    }
}

mod spl_token { pub const ID: super::Pubkey = super::Pubkey([TOKEN_KEY_BYTES]); }
enum ProgramError { InvalidAccountData, InvalidSeeds, IncorrectProgramId, InvalidInstructionData, IllegalOwner }
type ProgramResult = Result<(), ProgramError>;
struct AccountInfo<'a> {
    key: &'a Pubkey,
    owner: &'a Pubkey,
    data: &'a [u8],
    executable: bool,
}
impl<'a> AccountInfo<'a> {
    fn named(key: &'a Pubkey) -> Self {
        Self { key, owner: &Pubkey([0;32]), data: &[], executable: false }
    }
    fn data_len(&self) -> usize { self.data.len() }
    fn try_borrow_data(&self) -> Result<&'a [u8],ProgramError> { Ok(self.data) }
}

include!("controller_bodies.rs");

fn render<T>(answer: Result<Option<T>,ProgramError>, f: impl Fn(T)->String) -> String {
    match answer { Err(_) => "err".into(), Ok(None) => "-".into(), Ok(Some(x)) => f(x) }
}
fn address((pubkey,bump): (Pubkey,u8)) -> String { format!("{}/{}",csv(&pubkey.0),bump) }

fn main() {
    for line in include_str!("controller_cases.tsv").lines() {
        let r: Vec<_> = line.split('\t').collect();
        let k = |n: usize| key(r[n]);
        let n = |i: usize| r[i].parse::<u64>().unwrap();
        match r[0] {
            "wire" => {
                let data = bytes(r[1]);
                let policy = validate_admin_instruction_data(&data,&Pubkey([9;32]));
                let fee = validate_trade_fee_update(&data,n(2));
                let resolve = validate_permissionless_resolve_update(&data,n(3),n(4));
                let restart = render(restart_asset_index(&data),|i|i.to_string());
                let generation = render(generation_bound_asset(&data),|(i,t,a)|format!("{i}/{t}/{a}"));
                println!("wire {} {} {} {} {}",policy.is_ok(),fee.is_ok(),resolve.is_ok(),restart,generation);
            }
            "controller" => {
                let (g,m,p) = (k(1),k(2),k(3));
                let c = controller_address(&g,&m,&p);
                println!("controller {} {} {}",address(c),address(retired_market_address(&p,&m)),
                    seeds(&signer_seeds(&g,&m,&p,&[c.1])));
                for (key,owner,executable) in [(c.0,p,true),(g,p,true),(c.0,g,true),(c.0,p,false)] {
                    let market = AccountInfo { owner:&owner, ..AccountInfo::named(&m) };
                    let program = AccountInfo { executable, ..AccountInfo::named(&p) };
                    let bump = controller_bump(&id(), &AccountInfo::named(&g), &AccountInfo::named(&key),
                                               &market, &program);
                    println!("bump {}",bump.map_or_else(|_|"-".to_string(),|v|v.to_string()));
                }
            }
            "asset" => {
                let i = n(3) as u16;
                println!("asset {} {}",address(shutdown_insurance_operator_address(&k(1),i)),
                    address(asset_generation_witness_address(&k(2),i,n(4))));
            }
            "marker" => {
                let a = AccountInfo { key:&k(1),owner:&k(2),data:&bytes(r[3]),executable:false };
                let result = retired_market_marker_state(&id(),&a,&k(4),&k(5),&Pubkey::default());
                println!("marker {}",result.map_or_else(|_|"-".to_string(),|(ok,b)|format!("{ok}/{b}")));
            }
            "custody" => {
                let (gov, market, program) = (k(1),k(2),k(3));
                let (g, m, p) = (AccountInfo::named(&gov),AccountInfo::named(&market),AccountInfo::named(&program));
                let a = AccountInfo { key:&k(4),owner:&k(5),data:&bytes(r[6]),executable:false };
                let (admin,auth,op) = (k(7).0,k(8).0,k(9).0);
                println!("custody {} {} {}",validate_twap_custody_admin(&g,&m,&p,&a,admin,auth,op).is_ok(),
                    validate_subledger_custody_admin(&m,&p,&a,admin,auth,op).is_ok(),
                    validate_constrained_custody_admin(&g,&m,&p,&a,admin,auth,op).is_ok());
            }
            _ => panic!("unknown fixture"),
        }
    }
}
