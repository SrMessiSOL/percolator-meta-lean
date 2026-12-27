// Host TWAP library. Distinct from the twap-program auction and SPL token CPIs.
fn display_pool(value: Option<Market0Insurance>) -> String {
    value.map_or("-".to_string(), |p| {
        let snapshot = p.snapshot();
        format!("{},{},{},{},{},{},{}", snapshot.recovered_value, snapshot.outstanding_principal,
            p.retained_surplus_floor, p.surplus_buy_burn_bps, p.surplus(),
            opt(p.expected_floor().ok()), opt(p.withdrawable_surplus().ok()))
    })
}

fn display_schedule(value: Result<TwapBuyBurnSchedule, SurplusError>) -> String {
    value.map_or("-".to_string(), |s| format!("{},{},{},{},{},{}", s.start_slot, s.end_slot,
        s.total_budget, s.interval_slots, s.interval_count, s.surplus_buy_burn_bps))
}

fn bidder(id: u8) -> Pubkey {
    let mut bytes = [0; 32];
    bytes[0] = id;
    Pubkey(bytes)
}

fn display_bid(b: RegisteredBid) -> String {
    format!("{},{},{},{},{}", b.bidder.0[0], b.coin_atoms, b.usdc_atoms,
        b.filled_usdc_atoms, b.burned_coin_atoms)
}

fn display_fills(pull: Amount, burned: Amount, fills: &[BuyBurnFill]) -> String {
    let trades = fills.iter().map(|f| format!("{},{},{}", f.bidder.0[0], f.usdc_atoms, f.coin_atoms))
        .collect::<Vec<_>>().join("/");
    format!("{pull},{burned}:{trades}")
}

fn exercise(mut s: TwapBuyBurnState, mut p: Market0Insurance, mut bids: Vec<RegisteredBid>) {
    for slot in [0,10,11,12,12,14,16,100,u64::MAX] {
        let released = s.schedule.budget_released_by(slot);
        let target = s.schedule.next_interval_target_after(s.pulled_from_insurance);
        let next = s.next_releasable_budget_by(slot);
        let budget = s.executable_budget(p, &bids, slot);
        let plan = s.plan_execution(p, &bids, slot).map_or("-".to_string(), |a| {
            let mut projected = bids.clone();
            for u in a.bid_updates {
                projected[u.index].filled_usdc_atoms = u.filled_usdc_atoms;
                projected[u.index].burned_coin_atoms = u.burned_coin_atoms;
            }
            format!("{}:{}", display_fills(a.pull_amount, a.burned_coin_atoms, &a.fills),
                projected.iter().copied().map(display_bid).collect::<Vec<_>>().join("/"))
        });
        let status = s.execute(&mut p, &mut bids, slot).map_or("-".to_string(), |x|
            display_fills(x.pulled_from_insurance, x.burned_coin_atoms, &x.fills));
        println!("{} {} {} {} {} {} {},{} {} {}", opt(released.ok()), opt(target.ok()),
            opt(next.ok()), opt(budget.ok()), plan, status, s.pulled_from_insurance, s.burned_coin_atoms,
            display_pool(Some(p)), bids.iter().copied().map(display_bid).collect::<Vec<_>>().join("/"));
    }
}

fn surplus_tests() {
    for (balance,principal) in [(0,0),(0,10),(1,10),(10,10),(19,10),(1001,0),(u128::MAX,1)] {
        let value = Market0Surplus { recovered_value: balance, outstanding_principal: principal };
        let default = Market0Insurance::new(balance, principal).unwrap();
        for bps in [0,1,5000,8000,10000,10001,u16::MAX] {
            let mut reset = default;
            let changed = reset.set_surplus_buy_burn_bps(bps).ok().map(|_| reset);
            let pool = Market0Insurance::new_with_buy_burn_bps(balance, principal, bps);
            println!("{} {} {} {} {} {} {} {} {}", value.surplus(),
                opt(value.buy_burn_budget().ok()), opt(value.buy_burn_budget_at_bps(bps).ok()),
                opt(value.retained_surplus().ok()), opt(value.retained_surplus_at_bps(bps).ok()),
                display_pool(Some(default)), display_pool(pool.ok()), display_pool(changed),
                validate_surplus_buy_burn_bps(bps).is_ok());
            let Ok(p) = pool else { continue };
            for amount in [0,1,2,7,10,11,31,1000,u128::MAX] {
                let mut lost = p;
                let loss = lost.record_loss(amount).ok().map(|_| lost);
                let recovery = loss.and_then(|mut v| v.record_profit(11).ok().map(|_| v));
                let mut gain = p;
                let profit = gain.record_profit(amount).ok().map(|_| gain);
                let pulled = profit.and_then(|mut v| v.pull_surplus(1).ok().map(|_| v));
                println!("{} {} {} {}", display_pool(loss), display_pool(recovery),
                         display_pool(profit), display_pool(pulled));
            }
        }
    }

    for bps in [0,8000,10000] {
        let mut p = Market0Insurance::new_with_buy_burn_bps(100, 80, bps).unwrap();
        p.record_loss(91).unwrap();
        p.record_profit(198).unwrap();
        for (start,width,count) in [(0,1,0),(1,1,1),(10,0,10),(10,10,20),(0,600,150),
                                     (0,1,151),(u64::MAX,1,1),(1,u64::MAX,2)] {
            type S = TwapBuyBurnSchedule;
            println!("{} {} {} {} {} {} {}", display_schedule(S::new(start,count,p)),
                display_schedule(S::new_with_buy_burn_bps(start,count,p,bps)),
                display_schedule(S::market_0_default(start,p)),
                display_schedule(S::market_0_default_with_buy_burn_bps(start,p,bps)),
                display_schedule(S::new_interval(start,width,count,p)),
                display_schedule(S::new_interval_with_buy_burn_bps(start,width,count,p,bps)),
                validate_twap_interval_count(count).is_ok());
        }
    }

    let mut book = Vec::new();
    for (id,coin,usdc,filled,burned) in [(0,1,1,0,0),(1,15,5,0,0),(2,21,7,0,0),(3,4,40,0,0),
        (4,12,7,2,1),(5,17,19,7,17),(6,1,1,2,0),(7,11,13,1,12),(8,0,1,0,0),(9,1,0,0,0),
        (10,u128::MAX,3,0,0)] {
        let b = RegisteredBid { bidder: bidder(id), coin_atoms: coin, usdc_atoms: usdc,
                                filled_usdc_atoms: filled, burned_coin_atoms: burned };
        let new = RegisteredBid::new(b.bidder,coin,usdc);
        let pending = RegisteredBid::pending_coin_for_usdc(b.bidder,coin,usdc);
        for amount in [0,1,2,3,5,7,40,u128::MAX] {
            let coin = b.coin_for_fill(amount).ok().map(|v| v.unwrap_or(0));
            println!("{} {} {} {} {} {} {}", new.map_or("-".to_string(), display_bid),
                pending.map_or("-".to_string(), display_bid), opt(b.remaining_usdc().ok()),
                opt(b.remaining_coin().ok()), opt(coin), rankable_bid(0,b).is_some(),
                validate_fresh_bid(b).is_ok());
        }
        book.push(b);
    }
    for bids in [book.clone(), vec![], vec![book[1];64], vec![book[1];65],
                 vec![RegisteredBid::new(bidder(1),u128::MAX,1).unwrap(),book[1]]] {
        println!("{}", top_bid_indices(&bids).map_or("-".to_string(), |xs| xs.iter()
            .map(ToString::to_string).collect::<Vec<_>>().join(",")));
        for gain in [0,3,101] {
            let mut p = Market0Insurance::new(113,100).unwrap();
            if gain > 0 { p.record_profit(gain).unwrap(); }
            let schedule = TwapBuyBurnSchedule::new_interval(10,2,3,p).unwrap();
            exercise(TwapBuyBurnState::new(schedule), p, bids.clone());
            p.record_loss(113).unwrap();
            exercise(TwapBuyBurnState::new(schedule), p, bids.clone());
        }
    }
}
