// Test-only driver appended to the unmodified pinned Rust functions by
// differential.py. Compare the committed state of successful operations.
// On error no intermediate mutation would be committed by the runtime.
#[derive(Default, Clone, Copy, PartialEq, Eq)]
struct Pubkey([u8; 32]);

impl Pubkey {
    fn new_from_array(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }
}

impl AsRef<[u8]> for Pubkey {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

fn bytes(d: &[u8]) -> String {
    d.iter().map(u8::to_string).collect::<Vec<_>>().join(",")
}

fn seeds(parts: &[&[u8]]) -> String {
    parts.iter().map(|p| bytes(p)).collect::<Vec<_>>().join("/")
}

fn pool(generation: u64, supply: u128, principal: u64, policy: u8) -> Pool {
    Pool {
        mint: Pubkey([1; 32]),
        asset_id: 0x0102030405060708,
        vault: Pubkey([2; 32]),
        outstanding_principal: principal,
        policy,
        domain: 1,
        bump: 251,
        share_generation: generation,
        market_slab: Pubkey([3; 32]),
        percolator_program: Pubkey([4; 32]),
        vote_authority: Pubkey([5; 32]),
        total_shares: supply,
        coin_mint: Pubkey([6; 32]),
        deposit_deadline_slot: 90001,
        deposit_window_slots: 89000,
        deposit_start_slot: 1001,
        bootstrap_delay_slots: 123456,
    }
}

fn position(generation: u64, shares: u128) -> Position {
    Position {
        pool: Pubkey([7; 32]),
        owner: Pubkey([8; 32]),
        principal: 0x1020304050607080,
        withdrawn_amount: 57,
        withdrawn: false,
        start_slot: 5001,
        vote_locked: true,
        terminal_returned: false,
        terminal_return_slot: None,
        share_generation: generation,
        shares,
    }
}

fn decoded_pool(raw: &[u8]) -> String {
    Pool::deserialize(raw).map_or("-".into(), |p| {
        // Expand into the current layout to observe defaulted legacy fields.
        let mut out = [0; POOL_SIZE];
        p.serialize(&mut out).unwrap();
        format!(
            "{} {} {}",
            p.is_insurance(),
            p.owner_claims_cleared(),
            bytes(&out)
        )
    })
}

fn decoded_position(raw: &[u8]) -> String {
    Position::deserialize(raw).map_or("-".into(), |p| {
        let mut out = [0; POSITION_SIZE];
        p.serialize(&mut out).unwrap();
        bytes(&out)
    })
}

fn wire_tests() {
    use PoolSeedVersion::*;
    for policy in [0, 1] {
        for (principal, supply) in [(0, 0), (0, 1), (9, u128::MAX)] {
            let p = pool(U40_MAX, supply, principal, policy);
            let b = PoolSeedBytes::new(&p);
            println!(
                "{}",
                seeds(&pool_seeds_full(
                    &p.mint,
                    &b.asset_id,
                    &p.market_slab,
                    &p.percolator_program,
                    &p.coin_mint,
                    &b.policy,
                    &b.domain,
                    &b.deposit_window_slots,
                    &b.deposit_start_slot,
                    &b.bootstrap_delay_slots,
                ))
            );
            for v in [Base, Market, Coin, PolicyDomain, Window, Start, Bootstrap] {
                println!("{}", seeds(&b.signer_seeds(&p, v)));
            }
            for n in [95, 96, 97, 160, 192, 208, 216, 240, 256, 264, 271, 272, 283] {
                let mut d = vec![0xA5; n];
                let raw = p.serialize(&mut d).map_or("-".into(), |_| bytes(&d));
                println!("{} {}", raw, decoded_pool(&d));
            }
        }
    }
    for offset in [0, 88, 90] {
        let mut d = [0; POOL_SIZE];
        pool(7, 255, 8, 1).serialize(&mut d).unwrap();
        d[offset] = 2;
        println!("{}", decoded_pool(&d));
    }
    let p = position(7, 1);
    println!("{}", seeds(&position_seeds(&p.pool, &p.owner)));
    let mut snapshot = p.principal.to_le_bytes().to_vec();
    snapshot.extend(p.start_slot.to_le_bytes());
    snapshot.push(99);
    for n in 0..=17 {
        let d = &snapshot[..n];
        let mut a = d;
        let mut b = d;
        let first = read_u8(&mut a).map_or("-".into(), |v| format!("{}:{}", v, bytes(a)));
        let word = read_u64(&mut b).map_or("-".into(), |v| format!("{}:{}", v, bytes(b)));
        println!(
            "{} {} {}",
            first,
            word,
            require_full_exit_snapshot(&mut &d[..], &p).is_ok()
        );
    }
    for off in [0, 8] {
        let mut d = snapshot[..16].to_vec();
        d[off] ^= 1;
        println!(
            "{}",
            require_full_exit_snapshot(&mut d.as_slice(), &p).is_ok()
        );
    }
    for mode in 0..6 {
        let mut p = position(U40_MAX, u128::MAX);
        if mode != 0 {
            p.terminal_returned = mode != 5;
            p.withdrawn = true;
            p.principal = 0;
            p.terminal_return_slot = [
                None,
                None,
                Some(0),
                Some(U40_MAX - 1),
                Some(U40_MAX),
                Some(7),
            ][mode];
        }
        for n in [95, 96, 97, 104, 105, 119, 120, 136] {
            let mut d = vec![0xA5; n];
            if p.serialize(&mut d).is_err() {
                println!("-");
            } else {
                println!("{} {}", bytes(&d), decoded_position(&d));
            }
        }
    }
    for offset in [0, 88, 97, 98, 99] {
        let mut d = [0; POSITION_SIZE];
        p.serialize(&mut d).unwrap();
        if offset == 99 {
            d[98] = 1;
        } else {
            d[offset] = 2;
        }
        println!("{}", decoded_position(&d));
    }
}

fn show_plan<E>(p: Result<InsuranceWithdrawalPlan, E>) -> String {
    p.map_or("-".into(), |p| {
        format!(
            "{},{},{}",
            p.gross_withdrawal, p.redeposit[0], p.redeposit[1]
        )
    })
}

fn domain_tests() {
    use percolator_accounting::{
        plan_insurance_withdrawal_to_domains, InsuranceAssetBalance, InsuranceDomainBalance,
    };
    let max = u128::MAX;
    // Long, short, long capacity, short capacity, global balance, global capacity.
    for (l, r, lc, rc, total, cap) in [
        (0, 0, 0, 0, 0, 0),
        (2, 3, 2, 3, 5, 5),
        (3, 2, 3, 2, 5, 5),
        (5, 5, 5, 5, 10, 10),
        (5, 5, 2, 4, 10, 6),
        (5, 5, 5, 5, 10, 3),
        (5, 5, 0, 4, 10, 4),
        (0, 7, 0, 7, 7, 7),
        (5, 5, 0, 0, 10, 1),
        (5, 5, 6, 4, 10, 10),
        (7, 0, 7, 0, 6, 6),
        (max, 1, 1, 1, max, 2),
        (max - 5, 5, max - 5, 5, max, max),
        (1 << 100, 1 << 100, 1 << 100, 1 << 100, 1 << 101, 1 << 101),
    ] {
        let domain = |remaining_atoms, withdrawable_atoms| InsuranceDomainBalance {
            remaining_atoms,
            withdrawable_atoms,
        };
        let b = InsuranceAssetBalance {
            domains: [domain(l, lc), domain(r, rc)],
            remaining_atoms: total,
            withdrawable_atoms: cap,
        };
        let balances = insurance_domain_balances(b);
        for amount in [0u64, 1, 2, 3, 5, 9, u64::MAX] {
            let up = insurance_deposit_domain_delta(balances, amount);
            let down = insurance_withdraw_domain_delta(balances, amount);
            println!(
                "{},{} {},{} {},{}",
                balances[0], balances[1], up[0], up[1], down[0], down[1]
            );
        }
        for payout in [0, 1, 2, 4, 5, 7, 10, 1 << 100, max] {
            for split in [
                [0, 0],
                [0, 1],
                [1, 0],
                [2, 1],
                [3, 4],
                [0, 5],
                [5, 0],
                [l, r],
                [max, 1],
            ] {
                println!(
                    "{} {}",
                    show_plan(insurance_withdrawal_plan(b, payout, split)),
                    show_plan(plan_insurance_withdrawal_to_domains(b, payout, split))
                );
            }
        }
    }
}

fn generation_tests() {
    let generations = [
        0u64,
        1,
        (1 << 20) - 1,
        1 << 20,
        19 << 20,
        20 << 20,
        127 << 20,
        128 << 20,
        U40_MAX,
        1 << 40,
    ];
    for generation in generations {
        for supply in [0u128, 1, 2, 3, 1 << 64, 1 << 127, u128::MAX] {
            for (amount, balance) in [
                (0, 0),
                (1, 0),
                (1, 1),
                (2, 5),
                (7, 1),
                (u64::MAX, 0),
                (u64::MAX, u64::MAX),
            ] {
                let mut p = pool(generation, supply, amount, 0);
                let recap = begin_fully_impaired_recapitalization(&mut p, balance)
                    .map_or("-".into(), |_| {
                        format!("{},{}", p.share_generation, p.total_shares)
                    });
                let mut p = pool(generation, supply, amount, 0);
                let scale = rescale_insurance_shares(&mut p).map_or("-".into(), |_| {
                    format!("{},{}", p.share_generation, p.total_shares)
                });
                let mut p = pool(generation, supply, amount, 0);
                let mint = mint_insurance_shares_with_capacity(&mut p, amount, balance)
                    .map_or("-".into(), |(m, v)| {
                        format!("{},{},{},{}", p.share_generation, p.total_shares, m, v)
                    });
                println!("{} {} {}", recap, scale, mint);
            }
            for current in generations {
                let mut p = position(generation, supply);
                let m =
                    move_position_to_current_share_generation(&mut p, &pool(current, supply, 1, 0))
                        .map_or("-".into(), |active| {
                            format!("{},{},{}", p.share_generation, p.shares, active)
                        });
                println!("{}", m);
            }
        }
    }
}

fn insurance_tests() {
    wire_tests();
    domain_tests();
    generation_tests();
}
