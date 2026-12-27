import DecisionGov.BidBook
import Std.Data.HashMap

/- Compare the TWAP configuration, reusable program and escrow book with the
   original Rust library. Solana PDA lookups depend on the full query built
   by the Lean model, including the length and order of all individual seeds. -/
set_option autoImplicit false
open DecisionGov DecisionGov.Twap
open DecisionGov.V16 (Pubkey)

private def csv (a : Array UInt8) := String.intercalate "," (a.toList.map toString)
private def k := bidderKey

private def readByte (s : String) : IO UInt8 := do
  let some n := s.toNat? | throw <| IO.userError "invalid PDA byte"
  if n > 255 then throw <| IO.userError "PDA byte overflow"
  return n.toUInt8

private def findAddress (path : String) : IO FindAddress := do
  let mut table : Std.HashMap String (Pubkey × UInt8) := {}
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let [query, raw, bump] := line.trimAscii.toString.splitOn "\t" | throw <| IO.userError "invalid PDA row"
    let bytes := (← (raw.splitOn ",").mapM readByte).toArray
    if h : bytes.size = 32 then
      table := table.insert query (⟨bytes,h⟩,← readByte bump)
    else throw <| IO.userError "invalid PDA width"
  if table.size != 134 then throw <| IO.userError "missing PDA queries"
  return fun seeds pid =>
    table[String.intercalate ";" (csv pid.toArray :: seeds.map (fun b => csv b.data))]!

private def p (key : Pubkey) : String :=
  if key == k key[0].toNat then toString key[0] else csv key.toArray
private def opt {α : Type} (x : Option α) (f : α → String) := (x.map f).getD "-"
private def need {α : Type} (x : Option α) : IO α :=
  match x with
  | some value => pure value
  | none => throw <| IO.userError "valid TWAP fixture refused"
private def keys (xs : List Pubkey) := String.intercalate "/" (xs.map p)

private def chain (c : TwapAuthorityChain) :=
  s!"{keys [c.metadaoFutarchy,c.squads,c.twapProgram,c.market,c.twapPda]}/{c.bump}/{c.pdaBumpSeed[0]}"

private def accounts (w : TwapWithdrawAccounts) :=
  keys [w.percolatorProgram,w.market,w.twapPdaCollateralToken,w.marketVaultToken,
        w.percolatorVaultAuthority,w.tokenProgram]

private def config (c : TwapProgramConfig) :=
  s!"{chain c.chain} {p c.controller} {c.domain} {c.bps} {accounts c.withdrawAccounts}"

private def schedule (s : Schedule) :=
  s!"{s.startSlot}/{s.endSlot}/{s.totalBudget}/{s.width}/{s.count}/{s.bps}"

private def program (t : ReusableTwapProgram) :=
  s!"{config t.config} {schedule t.state.schedule} {t.pulledFromInsurance} {t.burnedCoinAtoms}"

private def bid (b : Bid) :=
  s!"{p (k b.bidder)}/{b.coin}/{b.usdc}/{b.filled}/{b.burned}"

private def instruction (ix : V16.Instruction) : String := Id.run do
  let mut raw := ix.programId.toArray
  for a in ix.accounts do
    raw := ((raw ++ a.pubkey.toArray).push a.isSigner.toUInt8).push a.isWritable.toUInt8
  return csv (raw ++ ix.data.data)

private def execution (e : PermissionlessBuyBurnExecution) :=
  let plan := e.buyBurn.plan
  let fills := String.intercalate ";" (plan.fills.map fun f => s!"{p (k f.bidder)}/{f.usdc}/{f.coin}")
  s!"{p e.caller} {p e.insuranceOperatorPda} {e.domain} {opt e.withdrawIx instruction} {plan.pull} {plan.burned} [{fills}]"

private def fillTests (initial : ReusableTwapProgram) (w : TwapWithdrawAccounts)
    (pool : Market0Insurance) : IO Unit := do
  for domain in ([0,1] : List UInt8) do
    for ledger in [none,some (k 11)] do
      for mode in [:5] do
        let mut t := { initial with config := ← need (initial.config.reconfigureDomain (k 2) domain) }
        let mut insurance := if mode == 3 then { pool with bps := 1 } else pool
        let mut bids : List Bid := [⟨16,700,300,0,0⟩,⟨17,100000,60000,0,0⟩]
        let caller := if mode == 1 then k 0 else k 12
        let withdraw := if mode == 2 then { w with tokenProgram := k 9 } else w
        if mode == 4 then
          t := { t with state := { t.state with schedule := { t.state.schedule with bps := 1 } } }
        for slot in ([0,100,699,700,701,1300,90100,90100,maxSlot.toUInt64] : List UInt64) do
          let answer := t.acceptBidsPermissionlessly ⟨caller,slot,withdraw,ledger⟩ insurance bids
          if let some (updated,result) := answer then
            t := updated
            insurance := result.buyBurn.insurance
            bids := result.buyBurn.plan.bids
          let summary := opt (answer.map Prod.snd) execution
          let amounts := s!"{insurance.balance} {insurance.reservedPrincipal} {insurance.retainedSurplusFloor} {insurance.bps}"
          IO.println s!"fill {summary} {program t} {amounts} {String.intercalate " " (bids.map bid)}"

private def authorityTests (find : FindAddress) : IO Unit := do
  let pair := defaultMarket0Pair
  let risk := defaultMarketRiskConfig
  IO.println s!"{pair.base} {pair.quote} {risk.maxLeverage} {risk.initialMarginBps} {risk.maxAccrualDtSlots} {p associatedTokenProgramId}"
  for i in [:5] do
    let idAt := fun n => if n == i then k 0 else k n
    let c := TwapAuthorityChain.new find (idAt 1) (idAt 2) (idAt 3) (idAt 4)
    IO.println s!"chain {opt c chain}"
  let a ← need (TwapAuthorityChain.new find (k 1) (k 2) (k 3) (k 4))
  let w : TwapWithdrawAccounts := ⟨k 5,k 4,k 6,k 7,k 9,k 8⟩
  let c ← need (TwapProgramConfig.initialize a (k 2) 1 w)
  for u in [w,{w with percolatorProgram := k 0},{w with market := k 0},
      {w with twapPdaCollateralToken := k 0},{w with marketVaultToken := k 0},
      {w with percolatorVaultAuthority := k 0},{w with tokenProgram := k 0},
      {w with market := k 12},{w with tokenProgram := k 12}] do
    let created := TwapProgramConfig.initialize a (k 2) 1 u
    let withdraw := opt (c.percolatorWithdrawAccounts u) fun x =>
      keys [x.program,x.authority,x.market,x.destinationToken,x.vaultToken,x.vaultAuthority,x.tokenProgram]
    IO.println s!"withdraw {u.validateForMarket (k 4)} {opt created config} {withdraw}"
  for caller in [k 0,k 2,k 9] do
    let rates := [0,1,8000,10000,10001,65535]
    for domain in ([0,1,2,255] : List UInt8) do
      let changed := c.reconfigureDomain caller domain
      IO.println s!"domain {changed.isSome} {config (changed.getD c)}"
      for bps in rates do
        let created := TwapProgramConfig.initializeWithBuyBurnBps a caller domain bps w
        IO.println s!"init {opt created config}"
    for bps in rates do
      let changed := c.reconfigureSurplusBuyBurnBps caller bps
      IO.println s!"bps {changed.isSome} {config (changed.getD c)}"
  let pool ← need ((Market0Insurance.new 12000 12000).bind (·.recordProfit 70000))
  for start in [0,1,100,maxSlot-totalSlots,maxSlot-totalSlots+1,maxSlot] do
    let s := c.market0DefaultSchedule start pool
    let t := ReusableTwapProgram.initializeMarket0Default c start pool
    IO.println s!"schedule {opt s schedule} {opt t program}"
  let s ← need (c.market0DefaultSchedule 100 pool)
  for bps in [0,1,8000,10000] do
    let r := ReusableTwapProgram.initializeWithSchedule c {s with bps}
    IO.println s!"reuse {opt r program}"
  let initial ← need (ReusableTwapProgram.initializeMarket0Default c 100 pool)
  for caller in [k 2,k 9] do
    for next in [k 0,k 3,k 26] do
      for market in [k 4,k 5] do
        let t := { initial with state := { initial.state with pulled := 47, burned := 12 } }
        let v := { w with market, marketVaultToken := k 13 }
        let answer := t.rotateTwapProgram find caller next v
        let rot := opt (answer.map Prod.snd) fun x =>
          keys [x.market,x.oldTwapProgram,x.oldTwapPda,x.newTwapProgram,x.newTwapPda]
        IO.println s!"rotate {rot} {program ((answer.map Prod.fst).getD t)}"
  fillTests initial w pool

private def snapshot (a : BidRefundAtaSnapshot) :=
  let fields := keys [a.address,a.accountOwner,a.tokenOwner,a.mint]
  s!"{fields}/{opt a.closeAuthority p}/{opt a.delegate p}/{a.isInitialized}/{a.isFrozen}"

private def ata (find : FindAddress) (i : Nat) :=
  BidRefundAtaSnapshot.validFor find (k i) (k 7) (k 8) (k 3)

private def entry (e : BidBookEntry) := s!"{bid e.bid}:{snapshot e.refundAta}"

private def book (b : BidBook) :=
  let slots := b.bids.toList.zipIdx.filterMap fun (x,i) => x.map (fun v => s!"{i}:{entry v}")
  s!"{keys [b.coinMint,b.tokenProgram,b.twapProgram]} [{String.intercalate ";" slots}]"

private def placement (r : BidPlacement) :=
  let prev := opt r.evicted fun v =>
    s!"{p v.bidder}/{opt v.refundAta p}/{v.refunded}/{v.burned}/{v.unfilled}"
  s!"{r.index} {prev}"

private def inspectBook (b : BidBook) (find : FindAddress) (bidder : Pubkey)
    (current : Option BidRefundAtaSnapshot) : IO String := do
  let weak := b.weakestActiveBid.map Prod.fst
  let active ← need (b.activeBidIndexFor bidder)
  let slot := opt (b.reusableSlot find current) (fun r => opt r placement)
  return s!"{opt weak toString} {opt active toString} {slot}"

private def evictionTests (empty : BidBook) (find : FindAddress) : IO Unit := do
  let mut full := empty
  for i in [:64] do
    let id := i + 16
    let price := if i == 4 || i == 60 then 100 else 200+i
    let x ← need (Bid.new id price 100)
    let refund ← need (ata find id)
    let (b,placed) ← need (full.placeBid find x (k id) refund none)
    full := b
    IO.println s!"insert {placement placed} {← inspectBook full find (k id) none}"
  IO.println s!"full {book full}"
  let old ← need (full.bids[4]?.join)
  let v := old.bid
  let previous ← need (ata find 20)
  for candidate in [v,{v with burned := 100},{v with filled := 100},{v with burned := 101},
      {v with filled := 101},{v with filled := 20, burned := 42}] do
    let base := {full with bids := full.bids.setIfInBounds 4 (some {old with bid := candidate})}
    for current in [none,some previous,ata find 21,some {previous with isFrozen := true}] do
      IO.println s!"inspect {← inspectBook base find (k 80) current}"
      for (id,amount) in [(16,300),(80,1),(80,100),(80,101),(80,300)] do
        let x ← need (Bid.new id amount 100)
        let refund ← need (ata find id)
        let result := base.placeBid find x (k id) refund current
        let b := (result.map Prod.fst).getD base
        let changed := (b.bids.toList.zip base.bids.toList).zipIdx.filterMap fun ((a,prior),i) =>
          if a == prior then none else some s!"{i}:{opt a entry}"
        IO.println s!"evict {opt (result.map Prod.snd) placement} [{String.intercalate ";" changed}]"

private def bookTests (find : FindAddress) : IO Unit := do
  for (who,mint,token,pid) in [(16,7,8,3),(0,7,8,3),(16,0,8,3),(16,7,0,3),(16,7,8,0)] do
    let b := BidBook.new (k mint) (k token) (k pid)
    let a := BidRefundAtaSnapshot.validFor find (k who) (k mint) (k token) (k pid)
    IO.println s!"new {opt b book} {opt a snapshot}"
  let empty ← need (BidBook.new (k 7) (k 8) (k 3))
  let fresh ← need (Bid.new 16 100 100)
  let a ← need (ata find 16)
  let prev := {fresh with burned := 13, filled := 17}
  let held := {empty with bids := empty.bids.setIfInBounds 0 (some (prev.withRefundAta a))}
  for refund in [a,{a with address := k 0},{a with accountOwner := k 0},
      {a with tokenOwner := k 0},{a with mint := k 0},{a with address := k 12},
      {a with accountOwner := k 12},{a with tokenOwner := k 12},{a with mint := k 12},
      {a with closeAuthority := some a.tokenOwner},{a with closeAuthority := some (k 12)},
      {a with delegate := some a.tokenOwner},{a with isInitialized := false},{a with isFrozen := true}] do
    IO.println s!"ata {snapshot refund} {refund.validate find (k 16) (k 7) (k 8) (k 3)}"
    for caller in [k 0,k 16,k 17] do
      let placed := empty.placeBid find fresh caller refund none
      IO.println s!"place {opt (placed.map Prod.snd) placement} {book ((placed.map Prod.fst).getD empty)}"
      let withdrawn := held.withdrawBid find (k 16) caller refund
      let b := (withdrawn.map Prod.fst).getD held
      let amount := opt (withdrawn.map Prod.snd) fun r =>
        s!"{p r.bidder}/{p r.escrowAta}/{r.withdrawn}/{r.unfilled}"
      IO.println s!"withdraw {amount} {opt (b.closeBidEscrow find (k 16) caller) p} {book b}"
  for id in [16:82] do
    let owner := deriveBidEscrowPda find (k id) (k 3)
    let address := deriveAssociatedTokenAddress find owner (k 7) (k 8)
    IO.println s!"pda {p owner} {p address} {snapshot (← need (ata find id))}"
  for (coin,usdc,filled,burned) in [(0,1,0,0),(1,0,0,0),(2,2,1,0),(2,2,0,1),
      (1,maxAmount,0,0),(maxAmount,1,0,0),(maxAmount,2,0,0)] do
    let placed := empty.placeBid find ⟨16,coin,usdc,filled,burned⟩ (k 16) a none
    IO.println s!"bounds {opt (placed.map Prod.snd) placement} {book ((placed.map Prod.fst).getD empty)}"
  evictionTests empty find

def main (args : List String) : IO Unit := do
  let find ← findAddress (args.head?.getD "build/differential/bid_addresses.tsv")
  authorityTests find
  bookTests find
