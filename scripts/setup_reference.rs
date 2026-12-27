// The generated Cargo project places the pinned setup/src/lib.rs above this driver.
fn bytes(data: &[u8]) -> String {
    data.iter().map(u8::to_string).collect::<Vec<_>>().join(",")
}

fn dump(ixs: &[Instruction]) -> String {
    ixs.iter().map(|ix| {
        let accounts = ix.accounts.iter().map(|meta| {
            format!("{}:{}:{}", bytes(meta.pubkey.as_ref()), meta.is_signer, meta.is_writable)
        }).collect::<Vec<_>>().join("/");
        format!("{}|{}|{}", bytes(ix.program_id.as_ref()), accounts, bytes(&ix.data))
    }).collect::<Vec<_>>().join(";")
}

fn main() {
    println!("{}", default_raw_supply());
    // The original raw_supply deliberately panics on overflow. Lean returns none.
    std::panic::set_hook(Box::new(|_| {}));
    for base in [1u8, 95, 233] {
        let keys: [Pubkey; 5] = std::array::from_fn(|i| {
            Pubkey::new_from_array(std::array::from_fn(|j| base.wrapping_add((3 * i + 7 * j) as u8)))
        });
        let [a, b, c, d, e] = &keys;
        println!("{}", dump(&default_init_coin_ixs(a, b, c, d, e)));
        for decimals in [0u8, 6, 9, 18, 19, 20, 255] {
            for coins in [0u64, 1, 42_000_000, u64::MAX / 1_000_000, u64::MAX / 1_000_000 + 1, u64::MAX] {
                let plan = std::panic::catch_unwind(|| init_fixed_supply_coin_ixs(a, b, c, d, e, decimals, coins));
                match plan {
                    Ok(ixs) => println!("{}", dump(&ixs)),
                    Err(_) => {
                        // Only a supply overflow is an expected failure.
                        assert!(10u64.checked_pow(decimals.into()).and_then(|s| coins.checked_mul(s)).is_none());
                        println!("-");
                    }
                }
            }
        }
    }
}
