import DecisionGov.BookWire

/-!
Original TWAP book execution, percolator-meta d1a147c, twap-program/src/lib.rs
process_execute. Separate from the host library's schedule. Inputs are account
snapshots with authenticated keys, flags, PDA syscalls, Clock and v16 layout.
The returned CPI sequence and account writes are a single conditional plan.
The runtime must enforce all privileges and CPI outcomes atomically, including
actual vault balances and operator checks. No transaction is sent here.
-/
set_option autoImplicit false
namespace DecisionGov.BookExecution
open TwapWire
open MetaWire (le word)
open Auction (Pair cmpBid cmpRate executableIntegerPair maxExecutableIntegerPair)
open LegacyVote (Account)
open LegacyBallot (Call)
open Setup (tokenProgram)

structure Bid where
  slot : Nat
  coin : Nat
  usd : Nat
  deriving BEq, Repr

private def priority (a b : Bid) : Bool :=
  match cmpBid a.coin a.usd b.coin b.usd with
  | .gt => true
  | .lt => false
  | .eq => a.slot <= b.slot

/-- Input order is physical slot order. Empty slots are represented by (0,0).
An occupied zero leg is ineligible. Eligible legs must fit the u64 invariant
established by place_bid. Tied rates retain their original slot order. -/
def eligible (slots : List Pair) (num den : Nat) : Option (List Bid) := do
  guard (slots.length <= maxBids && num <= max128 && den <= max128)
  let mut bids : List Bid := []
  for (p,i) in slots.zipIdx do
    if p.1 == 0 || p.2 == 0 || cmpRate p.1 p.2 num den == .lt then continue
    guard (p.1 <= max64 && p.2 <= max64)
    bids := ⟨i,p.1,p.2⟩ :: bids
  return bids.mergeSort priority

/-- Own-rate preflight. The largest nominal quote may be valid even if it
is not an exact quote lot, provided the floored COIN leg is an exact lot. -/
private def nominal (ranked : List Bid) (budget : Nat) (excluded : List Nat) :
    Option (List (Bid × Nat)) := do
  let mut left := budget
  let mut chosen := []
  for b in ranked do
    if left == 0 then break
    if excluded.contains b.slot then continue
    let usd := min left b.usd
    let g := Nat.gcd b.coin b.usd
    let lot := b.usd / g
    let coin ← Auction.mulDivFloor usd b.coin b.usd
    let useUsd := if coin != 0 && coin % (b.coin / g) == 0 then usd else usd / lot * lot
    if useUsd == 0 then continue
    chosen := (b,useUsd) :: chosen
    left := left - useUsd
  return chosen -- last selected (the marginal bid) first

abbrev Fills := Array Pair
private def emptyFills : Fills := Array.replicate maxBids (0,0)
def totals (fills : Fills) : Pair :=
  fills.foldl (fun (c,u) p => (c+p.1,u+p.2)) (0,0)

private def stable (ranked : List Bid) (budget : Nat) : Option (Option (Bid × Fills)) := do
  let mut excluded := []
  for _ in [0:maxBids+1] do
    let chosen ← nominal ranked budget excluded
    let some (m,_) := chosen.head? | return none
    let mut retry := false
    let mut fills := emptyFills
    for (b,usd) in chosen do
      match ← executableIntegerPair usd m.coin m.usd b.coin b.usd with
      | some pair => fills := fills.setIfInBounds b.slot pair
      | none =>
        excluded := b.slot :: excluded
        retry := true
    if !retry then return some (m,fills)
  return none

/-- Revisit all rates at or above the stable price, including provisional
exclusions. Even with no unspent quote, a fill can gain more COIN. -/
private def enlarge (ranked : List Bid) (m : Bid) (budget : Nat) (fills : Fills) :
    Option Fills := do
  let spent := (totals fills).2
  guard (spent <= budget)
  let mut left := budget - spent
  let mut out := fills
  for b in ranked do
    if cmpBid b.coin b.usd m.coin m.usd == .lt then break
    let (oldCoin,oldUsd) ← out[b.slot]?
    if oldCoin == b.coin then continue
    let some (coin,usd) ← maxExecutableIntegerPair (oldUsd+left) m.coin m.usd b.coin b.usd
      | continue
    if coin <= oldCoin || usd < oldUsd then continue
    guard (usd - oldUsd <= left)
    out := out.setIfInBounds b.slot (coin,usd)
    left := left - (usd-oldUsd)
  return out

/-- Replay from the first skipped priority bid. Keep one marginal lot in
reserve and replace the result only for more quote, then more COIN on ties. -/
private def replay (ranked : List Bid) (m : Bid) (budget : Nat) (fills : Fills) :
    Option Fills := do
  let mut suffix := ranked
  for b in ranked do
    if b.slot == m.slot then return fills
    if (← fills[b.slot]?) == (0,0) then break
    suffix := suffix.drop 1
  let lot := m.usd / Nat.gcd m.coin m.usd
  let mut alt := fills
  for b in suffix do alt := alt.setIfInBounds b.slot (0,0)
  let mut left := budget - (totals alt).2
  let mut before := true
  let mut hasMarginal := false
  for b in suffix do
    if b.slot == m.slot then before := false
    let rate := cmpBid b.coin b.usd m.coin m.usd
    if rate == .lt || left == 0 then break
    let cap := if before then left - lot else left
    if cap == 0 then continue
    let some (coin,usd) ← maxExecutableIntegerPair cap m.coin m.usd b.coin b.usd | continue
    guard (usd <= left)
    alt := alt.setIfInBounds b.slot (coin,usd)
    left := left - usd
    if rate == .eq then hasMarginal := true
  let (origC,origU) := totals fills
  let (altC,altU) := totals alt
  if hasMarginal && (altU > origU || (altU == origU && altC > origC)) then return alt
  return fills

inductive Outcome where
  | roll
  | refund
  | trade
  deriving BEq, Repr

structure Clearing where
  outcome : Outcome
  marginal : Option Bid
  fills : Fills
  coin : Nat
  usd : Nat
  deriving BEq, Repr

/-- Bounded integer reconciliation, exactly 32 physical fill positions.
No cross-bid optimality is assumed. Totals of 32 u64 pairs fit u128. -/
def clear (slots : List Pair) (reserveNum reserveDen budget : Nat) : Option Clearing := do
  let _ ← BookWire.asU64 budget
  let ranked ← eligible slots reserveNum reserveDen
  let some (m,initialFills) ← stable ranked budget | do
    let state := if budget > 0 && !ranked.isEmpty then Outcome.refund else Outcome.roll
    return ⟨state,none,emptyFills,0,0⟩
  let expanded ← enlarge ranked m budget initialFills
  let fills ← replay ranked m budget expanded
  let (coin,usd) := totals fills
  guard (coin > 0 && usd > 0 && usd <= budget)
  return ⟨.trade,some m,fills,coin,usd⟩

private def patch (d : ByteArray) (i : Nat) (v : ByteArray) :=
  d.extract 0 i ++ v ++ d.extract (i+v.size) d.size

/-- Only occupied slots are rewritten. A refund-only book closes to claims.
A rolled round leaves all commitments and both placement clocks intact. -/
def settleBook (d : ByteArray) (now : UInt64) (budget : Nat) : Option (Clearing × ByteArray) := do
  let book ← loadBookHeader d
  let next := now.toNat + book.roundLength
  guard (book.state == 0 && now.toNat >= book.roundEnd && next <= max64)
  let mut legs := #[]
  for i in [0:maxBids] do
    let o := BookWire.slotOff i
    if d[o]? == some 1 then
      legs := legs.push (← BookWire.bookRdU128 d (o+98), ← BookWire.bookRdU128 d (o+114))
    else legs := legs.push (0,0)
  let result ← clear legs.toList book.reserveNum book.reserveDen budget
  let closed := result.outcome != .roll
  let flag := le (if closed then 1 else 0) 1
  let mut out := patch d 240 (le next 8 ++ flag)
  for i in [0:maxBids] do
    let o := BookWire.slotOff i
    if d[o]? != some 1 then continue
    let (coin,usd) ← result.fills[i]?
    let (escrow,_) ← legs[i]?
    guard (coin <= escrow)
    let refund := if closed then escrow-coin else 0
    out := patch out (o+1) flag
    out ← BookWire.bookWrU128 out (o+130) usd
    out ← BookWire.bookWrU128 out (o+146) refund
  return (result,out)

/-- Steps 1–3. Keep a carry for the combined pull and a separate carry for
the auction share of that pull. Insurance growth raises the protected floor. -/
structure Surplus where
  config : Config
  auction : Nat
  savings : Nat
  retained : Nat
  withdrawal : Accounting.InsuranceWithdrawalPlan
  deriving BEq

/-- A carry below the denominator cannot make the combined pull exceed
surplus, nor make the auction exceed the pull, for a valid policy. This
also applies to the post-purchase buyback share. -/
theorem carried_share_le (amount share carry denominator : Nat)
    (policy : share ≤ denominator) (digit : carry < denominator) :
    (amount * share + carry) / denominator ≤ amount := by
  have pos : 0 < denominator := Nat.zero_lt_of_lt digit
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).2
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left amount policy) digit

def carryStep (share : Nat) (state : Nat × Nat) (amount : Nat) :=
  let value := amount * share + state.2
  (state.1 + value / 10000, value % 10000)

/-- At fixed share, paid atoms plus the remaining fraction account for
every input numerator, including the starting fractional carry. -/
theorem carry_conservation (rounds : List Nat) (share : Nat) (start : Nat × Nat) :
    (rounds.foldl (carryStep share) start).1 * 10000 +
      (rounds.foldl (carryStep share) start).2 =
    start.1 * 10000 + start.2 + rounds.sum * share := by
  induction rounds generalizing start with
  | nil => simp
  | cons value rounds ih =>
    rw [List.foldl_cons,List.sum_cons,ih]
    simp only [carryStep,Nat.add_mul]
    omega

def splitSurplus (c : Config) (balance : Accounting.InsuranceAssetBalance)
    (exposed : Bool) : Option Surplus := do
  let surplus := if exposed then 0 else balance.remaining - c.reservedFloor
  let external := c.surplusBuyBurnBps + c.baseUnitSavingsBps
  let numerator := surplus * external + c.externalSurplusRemainderBps
  guard (external <= max128 && numerator <= max128)
  let (pull,remainder) := carryStep external (0,c.externalSurplusRemainderBps) surplus
  let auctionNum := if external == 0 then 0 else pull*c.surplusBuyBurnBps + c.auctionSplitRemainderBps
  guard (auctionNum <= max128)
  let auction := if external == 0 then 0 else auctionNum / external
  let carry := if external == 0 then 0 else (auctionNum % external) % 65536
  guard (auction <= pull && pull <= surplus)
  let retained := surplus - pull
  let floor := c.reservedFloor + retained
  guard (floor <= max128)
  let withdrawal ← if exposed || balance.remaining < c.reservedFloor then some ⟨0,⟨0,0⟩⟩ else
    Accounting.planInsuranceWithdrawalToDomains balance pull (Accounting.balancedInsuranceDomains floor)
  let config := { c with
    reservedFloor := floor, externalSurplusRemainderBps := remainder
    auctionSplitRemainderBps := carry }
  return ⟨config,auction,pull-auction,retained,withdrawal⟩

/-- Step 5. A missing or substituted key fails. A supplied, correctly keyed
but unusable token account burns the requested buyback instead. -/
structure Purchase where
  config : Config
  toSink : Nat
  burn : Nat
  deriving BEq

def splitPurchase (c : Config) (book : BookHeader) (now : UInt64)
    (total : Nat) (extra : List Account) : Option Purchase := do
  let mut next := c
  let mut sent := 0
  if book.sinkMode == 1 then
    let sink :: _ := extra | none
    guard (sink.key == book.coinSink)
    if now.toNat <= book.sinkCutoffSlot then
      let num := total * c.buybackBps + c.buybackRemainderBps
      guard (num <= max128)
      let (requested,remainder) := carryStep c.buybackBps (0,c.buybackRemainderBps) total
      next := { c with buybackRemainderBps := remainder }
      if (loadCoinSink sink book.coinMint).isSome then sent := requested
  guard (sent <= total && sent <= max64 && total-sent <= max64)
  return ⟨next,sent,total-sent⟩

/-- The engine's platform-specific v16 offsets are trusted external data
as in AccountWire. No market-provided value selects the layout. -/
structure MarketLayout where
  slots : AccountWire.Slots
  insurance : AccountWire.InsuranceOffsets
  mode : Nat
  sides : Accounting.Domains AccountWire.SideOffsets

def readSurplus (layout : MarketLayout) (c : Config) (slab : ByteArray) : Option Surplus := do
  let index := c.market0Domain.toNat
  let .ok balance := AccountWire.readAssetInsuranceBalance slab layout.slots index layout.insurance
    | none
  let .ok live := AccountWire.marketIsLive slab layout.mode | none
  let mut exposed := false
  if live then
    let .ok busy := AccountWire.assetHasPositionOrLossState slab layout.slots index layout.sides
      | none
    exposed := busy
  splitSurplus c balance exposed

private def signed (seeds : List ByteArray) (bump : UInt8) := seeds ++ [⟨#[bump]⟩]

def percVaultAuthority (r : Runtime) (slab program : ByteArray) :=
  (r.find program ["vault".toUTF8,slab]).1

private structure Context where
  cfg : Account
  book : Account
  auth : Account
  slab : Account
  vault : Account
  vaultAuth : Account
  perc : Account
  holding : Account
  settlement : Account
  escrow : Account
  coinEscrow : Account
  mint : Account
  extra : List Account
  authSeeds : List ByteArray
  escrowSeeds : List ByteArray
  config : Config
  header : BookHeader
  startingUsd : Nat

private def bindAccounts (r : Runtime) (now : UInt64) (accounts : List Account) :
    Option Context := do
  let signer :: cfg :: book :: auth :: slab :: vault :: vaultAuth :: perc :: holding ::
      settlement :: escrow :: coinEscrow :: mint :: token :: extra := accounts | none
  guard (signer.signer && token.key == tokenProgram && cfg.owner == r.program &&
    book.owner == r.program && cfg.writable && book.writable)
  let c ← Config.deserialize cfg.data
  let b ← loadBookHeader book.data
  guard (b.config == cfg.key && b.state == 0 && mint.key == b.coinMint &&
    mint.key == c.coinMint && coinEscrow.key == b.coinEscrow && settlement.key == b.settlementUsd &&
    slab.key == c.marketSlab && perc.key == c.percolatorProgram)
  let authSeeds := signed (authoritySeeds cfg.key) c.authorityBump
  let escSeeds := signed (escrowSeeds cfg.key) b.escrowBump
  guard (r.create r.program authSeeds == some auth.key && r.create r.program escSeeds == some escrow.key &&
    vaultAuth.key == percVaultAuthority r slab.key perc.key)
  let h ← unpackToken holding.data
  let su ← unpackToken settlement.data
  let ce ← unpackToken coinEscrow.data
  guard (holding.key == b.holding && h.owner == auth.key && h.mint == b.collateralMint &&
    su.owner == escrow.key && ce.owner == escrow.key && ce.mint == mint.key && now.toNat >= b.roundEnd)
  return ⟨cfg,book,auth,slab,vault,vaultAuth,perc,holding,settlement,escrow,coinEscrow,mint,extra,
    authSeeds,escSeeds,c,b,h.amount⟩

private def spl (tag : Nat) (src dst auth : ByteArray) (amount : Nat)
    (seeds : List ByteArray) : Call :=
  ⟨tokenProgram,[(src,false,true),(dst,false,true),(auth,true,false)],le tag 1 ++ le amount 8,seeds⟩

private def pullCalls (ctx : Context) (layout : MarketLayout) (s : Surplus) :
    Option (List Call × List Account) := do
  let mut extra := ctx.extra
  let mut savingsCalls := []
  if s.savings > 0 then
    let dest :: rest := extra | none
    guard (dest.key == ctx.config.baseUnitSavingsAccount && dest.key != ctx.holding.key &&
      dest.owner == tokenProgram && s.savings <= max64)
    let t ← unpackToken dest.data
    guard (t.mint == ctx.header.collateralMint && t.owner == ctx.auth.key && t.state == 1)
    savingsCalls := [spl 3 ctx.holding.key dest.key ctx.auth.key s.savings ctx.authSeeds]
    extra := rest
  let w := s.withdrawal
  if w.gross == 0 then return (savingsCalls,extra)
  let index := ctx.config.market0Domain.toNat
  if w.redeposit != ⟨0,0⟩ then
    let .ok authority := AccountWire.readAssetInsuranceAuthority ctx.slab.data layout.slots index
      | none
    guard (le authority 32 == ctx.auth.key)
  let base := [(ctx.auth.key,true,false),(ctx.slab.key,false,true),
    (ctx.holding.key,false,true),(ctx.vault.key,false,true)]
  let token := (tokenProgram,false,false)
  let pull := le 57 1 ++ le index 2 ++ le w.gross 16
  let mut calls : List Call := [⟨ctx.perc.key,base ++ [(ctx.vaultAuth.key,false,false),token],
    pull,ctx.authSeeds⟩]
  for (amount,i) in [w.redeposit.long,w.redeposit.short].zipIdx do
    if amount == 0 then continue
    let data := le 56 1 ++ le (2*index+i) 2 ++ le amount 16
    calls := calls ++ [⟨ctx.perc.key,base ++ [token],data,ctx.authSeeds⟩]
  return (calls ++ savingsCalls,extra)

private def purchaseCalls (ctx : Context) (p : Purchase) (usd : Nat) : List Call :=
  let send := if p.toSink == 0 then [] else
    [spl 3 ctx.coinEscrow.key ctx.header.coinSink ctx.escrow.key p.toSink ctx.escrowSeeds]
  let burn := if p.burn == 0 then [] else
    [spl 8 ctx.coinEscrow.key ctx.mint.key ctx.escrow.key p.burn ctx.escrowSeeds]
  send ++ burn ++ [spl 3 ctx.holding.key ctx.settlement.key ctx.auth.key usd ctx.authSeeds]

/-- Handler for the body after tag 8. Project exact successful classic-token
debits and credits to derive the post-pull holding balance. Percolator and SPL
are responsible for actually validating and effecting the listed operations.
An unsuccessful CPI invalidates the entire plan, including book and config. -/
def processExecute (r : Runtime) (layout : MarketLayout) (now : UInt64) (accounts : List Account)
    (data : ByteArray) : Option Plan := do
  guard (data.size == 0)
  let ctx ← bindAccounts r now accounts
  let s ← readSurplus layout ctx.config ctx.slab.data
  let (funding,extra) ← pullCalls ctx layout s
  let budget := ctx.startingUsd + s.auction
  guard (ctx.startingUsd + s.withdrawal.gross <= max64)
  let (result,d) ← settleBook ctx.book.data now budget
  let mut config := s.config
  let mut calls := funding
  if result.outcome == .trade then
    let p ← splitPurchase config ctx.header now result.coin extra
    config := p.config
    calls := calls ++ purchaseCalls ctx p result.usd
  let bytes ← config.serialize ctx.cfg.data
  return { writes := [{ctx.book with data := d},{ctx.cfg with data := bytes}], calls }

/-- Extend the TwapWire dispatch without opening the separate insurance
handoff, donation or resolution instructions. -/
def processInstruction (r : Runtime) (layout : MarketLayout) (now : UInt64)
    (accounts : List Account) (instruction : ByteArray) : Option Plan :=
  if instruction[0]? == some 8 then
    processExecute r layout now accounts (instruction.extract 1 instruction.size)
  else TwapWire.processInstruction r now accounts instruction

end DecisionGov.BookExecution
