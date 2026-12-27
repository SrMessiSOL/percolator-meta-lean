import DecisionGov.V16

/-!
Pure host model for percolator-meta@d1a147cc, twap/src/surplus.rs and
twap/src/twap_program.rs. The caller supplies authenticated keys, token
account snapshots and the Solana find_program_address operation. The seed
lists and program IDs are constructed here. No native PDA search, account
ownership proof, actual signature, CPI or token movement is performed.
An outer none denotes refusal. Returned updates must be committed together.
-/
set_option autoImplicit false
namespace DecisionGov.Twap
open V16 (Pubkey)

abbrev FindAddress := List ByteArray → Pubkey → Pubkey × UInt8
def associatedTokenProgramId : Pubkey :=
  ⟨#[140, 151, 37, 143, 78, 36, 137, 241, 187, 61, 16, 41, 20, 142, 13, 131, 11, 90, 19, 153, 218, 255, 16, 132, 4, 142, 123, 216, 219, 233, 248, 89], by decide⟩
private def bytes (k : Pubkey) := ByteArray.mk k.toArray
private def nonzero (k : Pubkey) := k != Vector.replicate 32 0

/-- Existing Bid identifiers are the little-endian integers of raw keys. -/
def bidderKey (id : Nat) : Pubkey :=
  Vector.ofFn fun i => (id >>> (8 * i.val)).toUInt8

def deriveAssociatedTokenAddress (find : FindAddress) (wallet mint tokenProgram : Pubkey) :=
  (find [bytes wallet, bytes tokenProgram, bytes mint] associatedTokenProgramId).1

def deriveBidEscrowPda (find : FindAddress) (bidder program : Pubkey) :=
  (find ["bid-escrow".toUTF8, bytes bidder] program).1

structure TwapAuthorityChain where
  metadaoFutarchy : Pubkey
  squads : Pubkey
  twapProgram : Pubkey
  market : Pubkey
  twapPda : Pubkey
  bump : UInt8
  deriving BEq

def TwapAuthorityChain.new (find : FindAddress) (dao squads program market : Pubkey) :
    Option TwapAuthorityChain := do
  guard ([dao, squads, program, market].all nonzero)
  let (pda, bump) := find ["market-0-twap".toUTF8, bytes market] program
  return ⟨dao, squads, program, market, pda, bump⟩

def TwapAuthorityChain.pdaBumpSeed (c : TwapAuthorityChain) : Vector UInt8 1 :=
  Vector.replicate 1 c.bump

structure TwapProgramRotation where
  market : Pubkey
  oldTwapProgram : Pubkey
  oldTwapPda : Pubkey
  newTwapProgram : Pubkey
  newTwapPda : Pubkey
  deriving BEq

structure TwapWithdrawAccounts where
  percolatorProgram : Pubkey
  market : Pubkey
  twapPdaCollateralToken : Pubkey
  marketVaultToken : Pubkey
  percolatorVaultAuthority : Pubkey
  tokenProgram : Pubkey
  deriving BEq

def TwapWithdrawAccounts.validateForMarket (w : TwapWithdrawAccounts) (market : Pubkey) : Bool :=
  w.market == market && [w.percolatorProgram, w.market, w.twapPdaCollateralToken,
    w.marketVaultToken, w.percolatorVaultAuthority, w.tokenProgram].all nonzero

structure TwapProgramConfig where
  chain : TwapAuthorityChain
  controller : Pubkey
  domain : UInt8
  bps : Nat
  withdrawAccounts : TwapWithdrawAccounts
  deriving BEq

structure PermissionlessBuyBurnRequest where
  caller : Pubkey
  slot : UInt64
  withdrawAccounts : TwapWithdrawAccounts
  insuranceLedger : Option Pubkey

structure PermissionlessBuyBurnExecution where
  caller : Pubkey
  insuranceOperatorPda : Pubkey
  domain : UInt8
  withdrawIx : Option V16.Instruction
  buyBurn : Execution

namespace TwapProgramConfig

def initializeWithBuyBurnBps (chain : TwapAuthorityChain) (controller : Pubkey) (domain : UInt8)
    (bps : Nat) (w : TwapWithdrawAccounts) : Option TwapProgramConfig := do
  guard (controller == chain.squads && domain ≤ 1 && bps ≤ bpsDenominator &&
    w.validateForMarket chain.market)
  return ⟨chain, controller, domain, bps, w⟩

def «initialize» (chain : TwapAuthorityChain) (controller : Pubkey) (domain : UInt8)
    (w : TwapWithdrawAccounts) :=
  initializeWithBuyBurnBps chain controller domain buyBurnBps w

def reconfigureDomain (c : TwapProgramConfig) (controller : Pubkey) (domain : UInt8) :=
  if controller == c.controller && domain ≤ 1 then some { c with domain } else none

def reconfigureSurplusBuyBurnBps (c : TwapProgramConfig) (controller : Pubkey) (bps : Nat) :=
  if controller == c.controller && bps ≤ bpsDenominator then some { c with bps } else none

def rotateTwapProgram (c : TwapProgramConfig) (find : FindAddress) (controller program : Pubkey)
    (w : TwapWithdrawAccounts) : Option (TwapProgramConfig × TwapProgramRotation) := do
  let old := c.chain
  guard (controller == c.controller && program != old.twapProgram && w.validateForMarket old.market)
  let chain ← TwapAuthorityChain.new find old.metadaoFutarchy old.squads program old.market
  return ({ c with chain, withdrawAccounts := w },
    ⟨old.market, old.twapProgram, old.twapPda, program, chain.twapPda⟩)

def market0DefaultSchedule (c : TwapProgramConfig) (startSlot : Nat) (insurance : Market0Insurance) :=
  Schedule.market0Default startSlot insurance c.bps

def percolatorWithdrawAccounts (c : TwapProgramConfig) (w : TwapWithdrawAccounts) :
    Option V16.WithdrawInsuranceAccounts := do
  guard (w.validateForMarket c.chain.market && w == c.withdrawAccounts)
  return ⟨w.percolatorProgram, c.chain.twapPda, w.market, w.twapPdaCollateralToken,
    w.marketVaultToken, w.percolatorVaultAuthority, w.tokenProgram⟩

def acceptBidsPermissionlessly (c : TwapProgramConfig) (r : PermissionlessBuyBurnRequest)
    (s : State) (insurance : Market0Insurance) (bids : List Bid) :
    Option PermissionlessBuyBurnExecution := do
  guard (nonzero r.caller && s.schedule.bps == c.bps && insurance.bps == c.bps)
  let a ← c.percolatorWithdrawAccounts r.withdrawAccounts
  let b ← s.execute insurance bids r.slot.toNat
  let ix ← if b.plan.pull = 0 then pure none else do
    let amount ← V16.amountOfNat b.plan.pull
    pure (some (V16.withdrawInsuranceDomainIx a r.insuranceLedger c.domain amount))
  return ⟨r.caller, c.chain.twapPda, c.domain, ix, b⟩

end TwapProgramConfig

structure ReusableTwapProgram where
  config : TwapProgramConfig
  state : State
  deriving BEq

namespace ReusableTwapProgram

def initializeWithSchedule (config : TwapProgramConfig) (schedule : Schedule) :
    Option ReusableTwapProgram :=
  if schedule.bps = config.bps then some ⟨config, State.new schedule⟩ else none

def initializeMarket0Default (config : TwapProgramConfig) (startSlot : Nat)
    (insurance : Market0Insurance) : Option ReusableTwapProgram := do
  initializeWithSchedule config (← config.market0DefaultSchedule startSlot insurance)

def acceptBidsPermissionlessly (p : ReusableTwapProgram) (r : PermissionlessBuyBurnRequest)
    (insurance : Market0Insurance) (bids : List Bid) :
    Option (ReusableTwapProgram × PermissionlessBuyBurnExecution) := do
  let result ← p.config.acceptBidsPermissionlessly r p.state insurance bids
  return ({ p with state := result.buyBurn.next }, result)

def rotateTwapProgram (p : ReusableTwapProgram) (find : FindAddress) (controller program : Pubkey)
    (w : TwapWithdrawAccounts) : Option (ReusableTwapProgram × TwapProgramRotation) := do
  let (config, result) ← p.config.rotateTwapProgram find controller program w
  return ({ p with config }, result)

def pulledFromInsurance (p : ReusableTwapProgram) := p.state.pulled
def burnedCoinAtoms (p : ReusableTwapProgram) := p.state.burned

theorem rotation_preserves_state {p q : ReusableTwapProgram} {f : FindAddress} {c prog : Pubkey}
    {w : TwapWithdrawAccounts} {r : TwapProgramRotation}
    (ok : p.rotateTwapProgram f c prog w = some (q, r)) : q.state = p.state := by
  unfold rotateTwapProgram at ok
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp ok
  cases h
  rfl

end ReusableTwapProgram

structure BidRefundAtaSnapshot where
  address : Pubkey
  accountOwner : Pubkey
  tokenOwner : Pubkey
  mint : Pubkey
  closeAuthority : Option Pubkey := none
  delegate : Option Pubkey := none
  isInitialized : Bool := true
  isFrozen : Bool := false
  deriving BEq

def BidRefundAtaSnapshot.validFor (find : FindAddress) (bidder mint token program : Pubkey) :
    Option BidRefundAtaSnapshot := do
  guard ([bidder, mint, token, program].all nonzero)
  let owner := deriveBidEscrowPda find bidder program
  let address := deriveAssociatedTokenAddress find owner mint token
  return { address, accountOwner := token, tokenOwner := owner, mint }

def BidRefundAtaSnapshot.validate (a : BidRefundAtaSnapshot) (find : FindAddress)
    (bidder mint token program : Pubkey) : Bool :=
  let owner := deriveBidEscrowPda find bidder program
  [a.address, a.accountOwner, a.tokenOwner, a.mint].all nonzero &&
    a.isInitialized && !a.isFrozen && a.address == deriveAssociatedTokenAddress find owner mint token &&
    a.accountOwner == token && a.tokenOwner == owner && a.mint == mint &&
    (a.closeAuthority.isNone || a.closeAuthority == some owner) && a.delegate.isNone

structure BidBookEntry where
  bid : Bid
  refundAta : BidRefundAtaSnapshot
  deriving BEq

def Bid.withRefundAta (bid : Bid) (refundAta : BidRefundAtaSnapshot) : BidBookEntry := ⟨bid, refundAta⟩

structure EvictedBid where
  bidder : Pubkey
  refundAta : Option Pubkey
  refunded : Nat
  burned : Nat
  unfilled : Nat
  deriving BEq

def EvictedBid.settle (bidder : Pubkey) (refund : Option Pubkey) (remaining left : Nat) : EvictedBid :=
  if refund.isSome then ⟨bidder, refund, remaining, 0, left⟩
  else ⟨bidder, none, 0, remaining, left⟩

theorem eviction_conserves (bidder : Pubkey) (refund : Option Pubkey) (remaining left : Nat) :
    let e := EvictedBid.settle bidder refund remaining left
    e.refunded + e.burned = remaining ∧ (e.refunded = 0 ∨ e.burned = 0) := by
  cases refund <;> simp [EvictedBid.settle]

/-- Changing the submitted address refuses eviction. The original address
    with invalid token state instead consumes the remaining COIN by burn. -/
def EvictedBid.fromEntry (find : FindAddress) (entry : BidBookEntry) (mint token program : Pubkey)
    (current : BidRefundAtaSnapshot) : Option EvictedBid := do
  let b := entry.bid
  guard (0 < b.bidder ∧ b.bidder < 2^256 ∧ b.filled ≤ b.usdc ∧ b.usdc ≤ maxAmount)
  guard (current.address == entry.refundAta.address)
  let remaining ← b.remainingCoin
  let bidder := bidderKey b.bidder
  let left := b.usdc - b.filled
  let refund := if current.validate find bidder mint token program then some current.address else none
  return EvictedBid.settle bidder refund remaining left

structure BidPlacement where
  index : Nat
  evicted : Option EvictedBid
  deriving BEq

structure WithdrawnBid where
  bidder : Pubkey
  escrowAta : Pubkey
  withdrawn : Nat
  unfilled : Nat
  deriving BEq

structure BidBook where
  coinMint : Pubkey
  tokenProgram : Pubkey
  twapProgram : Pubkey
  bids : Vector (Option BidBookEntry) maxBids
  deriving BEq

namespace BidBook

def new (mint token program : Pubkey) : Option BidBook := do
  guard ([mint, token, program].all nonzero)
  return ⟨mint, token, program, Vector.replicate maxBids none⟩

def activeBidIndexFor (s : BidBook) (bidder : Pubkey) : Option (Option Nat) := do
  for (item, i) in s.bids.toList.zipIdx do
    if let some e := item then
      if bidderKey e.bid.bidder == bidder then
        if (← e.bid.remainingCoin) != 0 then return some i
  return none

private def evict (s : BidBook) (find : FindAddress) (e : BidBookEntry)
    (current : Option BidRefundAtaSnapshot) : Option EvictedBid := do
  EvictedBid.fromEntry find e s.coinMint s.tokenProgram s.twapProgram (← current)

def reusableSlot (s : BidBook) (find : FindAddress) (current : Option BidRefundAtaSnapshot) :
    Option (Option BidPlacement) := do
  for (item, i) in s.bids.toList.zipIdx do
    match item with
    | none => return some ⟨i, none⟩
    | some e =>
      if (← e.bid.remainingCoin) = 0 then return some ⟨i, none⟩
      if (← e.bid.remainingUsdc) = 0 then return some ⟨i, some (← s.evict find e current)⟩
  return none

/-- Exact ratio comparison in Nat preserves the order of the Rust continued
    fraction comparison without placing an extra u128 bound on cross products. -/
private def better (a b : Bid) : Bool :=
  (a.coin - a.burned) * (b.usdc - b.filled) > (b.coin - b.burned) * (a.usdc - a.filled)

def weakestActiveBid (s : BidBook) : Option (Nat × BidBookEntry) := Id.run do
  let mut weak : Option (Nat × BidBookEntry) := none
  for (item, i) in s.bids.toList.zipIdx do
    if let some e := item then
      if e.bid.rankable then
        match weak with
        | none => weak := some (i, e)
        | some (_, old) => if better old.bid e.bid then weak := some (i, e)
  return weak

def validateFreshBid (b : Bid) := b.filled == 0 && b.burned == 0 && b.rankable

def placeBid (s : BidBook) (find : FindAddress) (b : Bid) (caller : Pubkey)
    (refund : BidRefundAtaSnapshot) (current : Option BidRefundAtaSnapshot) :
    Option (BidBook × BidPlacement) := do
  guard (validateFreshBid b && nonzero caller && caller == bidderKey b.bidder)
  guard (← s.activeBidIndexFor caller).isNone
  guard (refund.validate find caller s.coinMint s.tokenProgram s.twapProgram)
  let placement ← match ← s.reusableSlot find current with
    | some p => pure p
    | none => do
      let (i, weakest) ← s.weakestActiveBid
      guard (better b weakest.bid)
      pure (BidPlacement.mk i (some (← s.evict find weakest current)))
  let bids := s.bids.setIfInBounds placement.index (some (b.withRefundAta refund))
  return ({ s with bids }, placement)

def withdrawBid (s : BidBook) (find : FindAddress) (bidder caller : Pubkey)
    (escrow : BidRefundAtaSnapshot) : Option (BidBook × WithdrawnBid) := do
  guard (nonzero bidder && caller == bidder)
  let i ← (← s.activeBidIndexFor bidder)
  let e ← s.bids[i]?.join
  guard (escrow.validate find bidder s.coinMint s.tokenProgram s.twapProgram &&
    escrow.address == e.refundAta.address)
  guard (e.bid.filled ≤ e.bid.usdc ∧ e.bid.usdc ≤ maxAmount)
  let withdrawn ← e.bid.remainingCoin
  return ({ s with bids := s.bids.setIfInBounds i none },
    ⟨bidder, escrow.address, withdrawn, e.bid.usdc - e.bid.filled⟩)

def closeBidEscrow (s : BidBook) (find : FindAddress) (bidder caller : Pubkey) :
    Option Pubkey := do
  guard (nonzero bidder && caller == bidder)
  guard (← s.activeBidIndexFor bidder).isNone
  let owner := deriveBidEscrowPda find bidder s.twapProgram
  return deriveAssociatedTokenAddress find owner s.coinMint s.tokenProgram

end BidBook
end DecisionGov.Twap
