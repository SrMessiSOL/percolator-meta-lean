//! Test-only host adapter for the pinned TWAP instruction builders.
//! TWAP_SRC points at the original twap/src directory.
extern crate self as solana_program;

type Amount = u128;
type Slot = u64;

pub mod pubkey {
    pub type Pubkey = [u8; 32];
}

// Only the data fields and constructors used by percolator_v16.rs.
pub mod instruction {
    use super::pubkey::Pubkey;

    pub struct AccountMeta {
        pub pubkey: Pubkey,
        pub is_signer: bool,
        pub is_writable: bool,
    }

    impl AccountMeta {
        pub fn new(pubkey: Pubkey, is_signer: bool) -> Self {
            Self {
                pubkey,
                is_signer,
                is_writable: true,
            }
        }

        pub fn new_readonly(pubkey: Pubkey, is_signer: bool) -> Self {
            Self {
                pubkey,
                is_signer,
                is_writable: false,
            }
        }
    }

    pub struct Instruction {
        pub program_id: Pubkey,
        pub accounts: Vec<AccountMeta>,
        pub data: Vec<u8>,
    }
}

#[allow(dead_code)]
mod defaults {
    include!(concat!(env!("TWAP_SRC"), "/defaults.rs"));
}

#[allow(dead_code)]
mod v16 {
    include!(concat!(env!("TWAP_SRC"), "/percolator_v16.rs"));

    pub fn pushed(b: u16, x: u64, n: u128) -> Vec<u8> {
        let mut data = vec![71];
        push_u16(&mut data, b);
        push_u64(&mut data, x);
        push_u128(&mut data, n);
        data
    }
}

fn k(index: u8) -> pubkey::Pubkey {
    [index; 32]
}

fn bytes(data: Vec<u8>) {
    println!(
        "{}",
        data.iter().map(u8::to_string).collect::<Vec<_>>().join(",")
    );
}

fn emit(ix: instruction::Instruction) {
    let mut out = ix.program_id.to_vec();
    for account in ix.accounts {
        out.extend(account.pubkey);
        out.push(u8::from(account.is_signer));
        out.push(u8::from(account.is_writable));
    }
    out.extend(ix.data);
    bytes(out);
}

fn optional(value: Option<u64>) -> String {
    value.map_or_else(|| "-".into(), |n| n.to_string())
}

fn main() {
    use v16::*;
    let (program, admin, market, next) = (k(1), k(2), k(3), k(10));
    let setup = InitMarketAccounts {
        program,
        admin,
        market,
        collateral_mint: k(4),
    };
    let deposit = PercolatorAccounts {
        program,
        market,
        authority: admin,
        authority_token: k(5),
        vault_token: k(6),
        vault_authority: k(7),
        token_program: k(8),
    };
    let withdraw = WithdrawInsuranceAccounts {
        program,
        market,
        authority: admin,
        destination_token: k(5),
        vault_token: k(6),
        vault_authority: k(7),
        token_program: k(8),
    };
    for n in [
        0u128,
        1,
        255,
        256,
        9999,
        0x123456789abcdef,
        1 << 64,
        (1 << 127) + 3,
        u128::MAX,
    ] {
        let (x, b, d) = (n as u64, n as u16, n as u8);
        bytes(pushed(b, x, n));
        bytes(encode_withdraw_backing_bucket(d, n));
        bytes(encode_sync_backing_domain_ledger(d));
        bytes(encode_sync_insurance_ledger());
        emit(init_market_ix(
            setup,
            InitMarketConfig::default_permissionless(x),
        ));
        for ledger in [None, Some(k(9))] {
            emit(top_up_insurance_ix(deposit, ledger, n));
            emit(top_up_backing_bucket_ix(deposit, ledger, d, n, x));
            emit(withdraw_insurance_ix(withdraw, ledger, n));
            emit(withdraw_insurance_domain_ix(withdraw, ledger, d, n));
        }
        emit(update_authority_ix(program, admin, next, market));
        emit(update_asset_authority_ix(
            program, admin, next, market, b, d,
        ));
        emit(update_insurance_policy_ix(
            program,
            admin,
            market,
            b,
            d % 2 == 1,
            x,
        ));
        emit(update_backing_fee_policy_ix(
            program, admin, market, d, b, 2000,
        ));
        emit(update_fee_redirect_policy_ix(program, admin, market, b));
        emit(update_trade_fee_policy_ix(program, admin, market, x));
        emit(update_market_init_fee_policy_ix(program, admin, market, n));
        emit(default_hl_trade_fee_policy_ix(program, admin, market));
        emit(default_permissionless_market_init_fee_ix(
            program, admin, market,
        ));
        for ix in
            default_market_0_fee_capture_ixs(program, admin, market, next, &[(d, b), (1, 300)])
        {
            emit(ix);
        }
        for fees in [
            HlPostDiscountFees::base_perps(),
            HlPostDiscountFees::symmetric_post_discount(),
            HlPostDiscountFees {
                taker_milli_bps: x,
                maker_milli_bps: 1001,
            },
        ] {
            println!(
                "{},{},{},{},{}",
                fees.taker_milli_bps,
                fees.maker_milli_bps,
                optional(fees.symmetric_milli_bps()),
                optional(fees.symmetric_bps_ceiling()),
                optional(fees.symmetric_bps_floor())
            );
            match hl_post_discount_symmetric_trade_fee_policy_ix(program, admin, market, fees) {
                Some(ix) => emit(ix),
                None => println!("-"),
            }
        }
    }
}
