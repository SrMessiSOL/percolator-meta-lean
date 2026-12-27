// differential.py appends this test driver to the original accounting crate.
// The wrapper at da64be63 places the ID after the 16-byte header, native
// portfolio state and 104-byte matcher configuration (src/v16_program.rs).
mod percolator_prog {
    pub mod constants {
        pub const PORTFOLIO_ID_OFF: usize =
            16 + core::mem::size_of::<percolator::PortfolioAccountV16Account>() + 104;
    }
}

use std::io::{BufWriter, Write};
use percolator_prog::constants::PORTFOLIO_ID_OFF;

fn fmt<T: std::fmt::Display>(r: Result<T, ReadError>) -> String {
    r.map_or_else(|e| format!("{e:?}"), |v| v.to_string())
}

fn key(bytes: [u8; 32]) -> String {
    let lo = u128::from_le_bytes(bytes[..16].try_into().unwrap());
    let hi = u128::from_le_bytes(bytes[16..].try_into().unwrap());
    format!("{lo}:{hi}")
}

fn snapshot(p: PortfolioRewardSnapshot) -> String {
    format!("{},{},{},{},{},{},{},{},{},{},{},{}",
        key(p.market_group), key(p.portfolio), key(p.owner), p.portfolio_id,
        p.residual_crystallized_loss, p.residual_spent_principal, p.residual_received,
        p.funding_long_paid, p.funding_long_received, p.funding_short_paid, p.funding_short_received,
        p.has_reward_telemetry())
}

// Record the exact input bytes for Lean, without expected values or offsets.
fn emit(out: &mut impl Write, kind: u8, arg: usize, data: &[u8]) {
    out.write_all(&[kind]).unwrap();
    out.write_all(&arg.to_le_bytes()).unwrap();
    out.write_all(&(data.len() as u32).to_le_bytes()).unwrap();
    out.write_all(data).unwrap();

    let fields = match kind {
        0 => vec![
            fmt(bytes::<32>(data, arg).map(key)), fmt(read_u16(data, arg)),
            fmt(read_u32(data, arg)), fmt(read_u64(data, arg)), fmt(read_u128(data, arg)),
        ],
        1 => vec![
            fmt(validate_header(data, KIND_MARKET).map(|_| true)),
            fmt(validate_market(data).map(|_| true)),
            fmt(read_market_authority(data).map(key)),
            fmt(read_maintenance_fee_per_slot(data)),
            fmt(read_permissionless_market_init_fee(data)),
            fmt(read_trade_fee_base_bps(data)),
            fmt(read_permissionless_resolve_policy(data).map(|(a,b)| format!("{a},{b}"))),
            fmt(permissionless_resolution_matured(data, arg as u64)),
            fmt(all_secondary_assets_retired(data)),
            fmt(market_is_resolved_and_empty(data)), fmt(market_is_live(data)),
            fmt(market_slot_counts(data).map(|(a,b)| format!("{a},{b}"))),
        ],
        2 => vec![
            fmt(validate_asset(data, arg).map(|_| true)),
            fmt(asset_wrapper_offset(arg)), fmt(asset_engine_offset(arg)),
            fmt(read_asset_market_id(data, arg)),
            fmt(read_asset_backing_authority(data, arg).map(key)),
            fmt(read_asset_insurance_authority(data, arg).map(key)),
            fmt(read_asset_insurance_operator(data, arg).map(key)),
            fmt(read_asset_admin(data, arg).map(key)),
            fmt(asset_has_position_or_loss_state(data, arg)),
            fmt(read_asset_backing_balances(data, arg).map(|[l,r]| format!("{},{},{},{}",
                l.principal_atoms, l.earnings_atoms, r.principal_atoms, r.earnings_atoms))),
            fmt(read_asset_insurance_balance(data, arg).map(|v| {
                let [l,r] = v.domains;
                format!("{},{},{},{},{},{}", l.remaining_atoms, l.withdrawable_atoms,
                    r.remaining_atoms, r.withdrawable_atoms, v.remaining_atoms, v.withdrawable_atoms)
            })),
            fmt(read_asset_insurance_remaining(data, arg)),
        ],
        3 => {
            let account = [arg as u8; 32];
            vec![
                fmt(read_portfolio_reward_snapshot(data, &account).map(snapshot)),
                fmt(read_portfolio_reward_snapshot_for_cleanup(data, &account).map(snapshot)),
                fmt(read_portfolio_reward_snapshot_inner(data, &account, false).map(snapshot)),
                fmt(read_portfolio_reward_snapshot_inner(data, &account, true).map(snapshot)),
            ]
        }
        _ => unreachable!(),
    };
    println!("{} {} {} {}", kind, arg, data.len(), fields.join(" "));
}

fn header(kind: u8, len: usize) -> Vec<u8> {
    let mut d = vec![0; len];
    d[..8].copy_from_slice(&MAGIC.to_le_bytes());
    d[8..10].copy_from_slice(&VERSION.to_le_bytes());
    d[10] = kind;
    d
}

fn put(data: &mut [u8], off: usize, width: usize, value: u128) {
    data[off..off+width].copy_from_slice(&value.to_le_bytes()[..width]);
}

fn main() {
    assert_eq!(size_of::<usize>(), 8);
    let mut out = BufWriter::new(std::fs::File::create("build/differential/accounting.bin").unwrap());
    let mut case = |kind, arg, bytes: &[u8]| emit(&mut out, kind, arg, bytes);
    let raw: Vec<u8> = (0..=255).collect();
    for off in (0..=256).chain([usize::MAX - 1, usize::MAX]) {
        case(0, off, &raw);
    }

    let mut m = header(KIND_MARKET, asset_wrapper_offset(2).unwrap());
    m[16..48].copy_from_slice(&raw[17..49]);
    for (off, n, value) in [
        (112,16,u128::MAX), (128,16,1<<127), (144,8,257), (152,8,12), (160,8,41),
        (168,8,100), (214,2,1), (498,4,2), (745,4,2), (749,16,800), (765,16,510),
        (909,16,3), (1045,8,111),
    ] {
        put(&mut m, off, n, value);
    }
    for index in 0..2 {
        let w = asset_wrapper_offset(index).unwrap();
        for off in [24,56,88,368] {
            let start = (index * 31 + off) % 211;
            m[w+off..w+off+32].copy_from_slice(&raw[start..start+32]);
        }
        let base = asset_engine_offset(index).unwrap();
        for (off,n,v) in [
            (0,8,100 + index as u128), (499,16,250), (515,16,260),
            (955,16,10 * BOUND_SCALE), (1019,16,32), (1052,16,11 * BOUND_SCALE),
            (1116,16,65), (1141,16,1), (1213,16,BOUND_SCALE+1),
        ] {
            put(&mut m, base+off, n, v);
        }
    }
    for n in [0,7,8,9,10,11,47,48,127,128,143,144,151,152,159,160,167,168,175,176,215,
              216,501,502,748,749,796,797,956,957,1052,1053,1058,1059,m.len()] {
        case(1, 111, &m[..n]);
    }
    for clock in [0,112,113,usize::MAX] {
        case(1, clock, &m);
    }
    for (off,n,v) in [
        (0,1,3), (8,2,17), (10,1,2), (152,8,0), (168,8,112), (1045,8,112),
        (214,2,0), (214,2,2), (498,4,0), (498,4,3), (745,4,0), (1058,1,2),
    ] {
        let mut tmp = m.clone();
        put(&mut tmp, off, n, v);
        case(1, 110, &tmp);
        case(2, 1, &tmp);
    }
    let mut resolved = m.clone();
    resolved[1058] = 1;
    case(1, 0, &resolved);
    for off in [781,949] {
        let mut tmp = resolved.clone();
        tmp[off] = 1;
        case(1, 0, &tmp);
    }
    for i in [0,1,2,usize::MAX] {
        case(2, i, &m);
    }

    // Trigger each long/short position and loss field independently. Include
    // truncation at that field and at the next byte to test short circuits.
    let base = asset_engine_offset(1).unwrap();
    for off in [209,225,241,257,273,289,305,313,321,329,353,369,385,401,417,433,
                449,465,497,498,563,571] {
        let mut tmp = m.clone();
        tmp[base+off] = 1;
        for n in [base+off,base+off+1,m.len()] {
            case(2, 1, &tmp[..n]);
        }
    }
    for n in [24,55,56,87,88,119,120,368,399,400,512,519,520,1010,1043,1059,1467,
              1531,1564,1628,1653,1668,1669,1725,1740,1741] {
        case(2, 1, &m[..base-512+n]);
    }
    for off in [955,1052] {
        let mut tmp = m.clone();
        tmp[base+off] ^= 1;
        case(2, 1, &tmp);
    }

    // Solvency, total impairment, fractional reservations, global and vault
    // limits, an overspent domain and a pair whose sum overflows u128.
    for (vault,insured,reserved) in [(510,510,0),(310,500,3),(800,100,110),(0,0,0),
                                      (u128::MAX,u128::MAX,1)] {
        for (left,right,spent_l,spent_r) in [(250,260,0,0),(250,260,250,260),(250,260,25,7),
                (250,260,251,0),(7,0,0,1),(0,0,0,0),(u128::MAX,1,0,0),(0,u128::MAX,0,1)] {
            for credit in [0,1,BOUND_SCALE-1,BOUND_SCALE,BOUND_SCALE+1,u128::MAX] {
                let mut tmp = m.clone();
                for (off,value) in [(749,vault),(765,insured),(909,reserved),(base+499,left),
                    (base+515,right),(base+531,spent_l),(base+547,spent_r),(base+1141,credit),
                    (base+1213,credit/2)] {
                    put(&mut tmp, off, 16, value);
                }
                case(2, 1, &tmp);
            }
        }
    }

    let mut p = header(KIND_PORTFOLIO, PORTFOLIO_ID_OFF+8);
    p[16..48].fill(1);
    p[48..80].fill(2);
    p[80..112].fill(3);
    p[112] = 1;
    p[114] = 17;
    p[116..148].fill(3);
    put(&mut p, PORTFOLIO_ID_OFF, 8, 1<<63);
    case(3, 2, &p);
    case(3, 9, &p);
    for off in [196,212,228,244,260,276,292] {
        let mut tmp = p.clone();
        put(&mut tmp, off, 16, u128::MAX);
        case(3, 2, &tmp);
    }
    for off in [0,10,16,48,80,112,114,116,PORTFOLIO_ID_OFF] {
        let mut tmp = p.clone();
        let width = match off { 16 | 48 | 80 | 116 => 32, PORTFOLIO_ID_OFF => 8, _ => 1 };
        tmp[off..off+width].fill(0);
        case(3, 2, &tmp);
    }
    for n in [10,11,47,79,111,113,115,147,308,PORTFOLIO_ID_OFF+7] {
        case(3, 2, &p[..n]);
    }
    out.flush().unwrap();
}
