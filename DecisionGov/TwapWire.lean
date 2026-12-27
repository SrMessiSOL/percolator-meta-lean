import DecisionGov.LegacyBallot
import DecisionGov.Setup
import DecisionGov.Auction
import DecisionGov.AccountWire

/-!
percolator-meta d1a147c, twap-program/src/lib.rs. This is the program's
32-slot account format, distinct from the host library in DecisionGov.Twap.
Byte arrays are raw account and instruction bytes. An Option failure combines
the original errors. AccountInfo snapshots, the clock and both PDA syscalls
are trusted inputs. Plans describe projected writes and ordered external
operations. Apply all writes only after every privilege, rent, allocation,
PDA signature and CPI check has succeeded in the runtime.
-/
set_option autoImplicit false
namespace DecisionGov.TwapWire
open MetaWire (word le)
open LegacyVote (Account)
open LegacyBallot (Creation Call)
open Setup (systemProgram tokenProgram)

def max64 : Nat := 2^64 - 1
def max128 : Nat := 2^128 - 1
def configDisc := "TWAPCFG1".toUTF8
def bookDisc := "TWAPBOK1".toUTF8
private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def key (d : ByteArray) (i : Nat) := d.extract i (i+32)
private def patch (d : ByteArray) (i : Nat) (v : ByteArray) :=
  d.extract 0 i ++ v ++ d.extract (i+v.size) d.size

structure Config where
  coinMint : ByteArray
  marketSlab : ByteArray
  percolatorProgram : ByteArray
  squadsMultisig : ByteArray
  metadaoFutarchy : ByteArray
  surplusBuyBurnBps : Nat := 8000
  market0Domain : UInt8 := 0
  configBump : UInt8
  authorityBump : UInt8
  reservedFloor : Nat := max128
  baseUnitSavingsBps : Nat := 0
  buybackBps : Nat := 0
  baseUnitSavingsAccount : ByteArray := systemProgram
  custodyPool : ByteArray := systemProgram
  custodyPrincipal : Nat := 0
  custodyMode : UInt8 := 0
  rehandoffPending : Bool := false
  buybackRemainderBps : Nat := 0
  externalSurplusRemainderBps : Nat := 0
  auctionSplitRemainderBps : Nat := 0
  deriving BEq

private def carryOffset (size : Nat) : Option Nat :=
  if size == 232 then some 225 else if size == 264 then some 257
  else if size >= 272 then some 267 else none

def Config.deserialize (d : ByteArray) : Option Config := do
  let off ← carryOffset d.size
  guard (d.extract 0 8 == configDisc)
  let mode ← if d.size >= 272 then d[265]? else some (0 : UInt8)
  let pending ← if d.size >= 272 then d[266]? else some (0 : UInt8)
  let packed ← word d off 5
  guard (mode <= 2 && pending <= 1 && packed < 10000^3)
  let principal ← if d.size >= 272 then word d 257 8 else some 0
  return {
    coinMint := key d 8, marketSlab := key d 40, percolatorProgram := key d 72
    squadsMultisig := key d 104, metadaoFutarchy := key d 136
    surplusBuyBurnBps := ← word d 168 2, market0Domain := ← d[170]?
    configBump := ← d[171]?, authorityBump := ← d[172]?, reservedFloor := ← word d 173 16
    baseUnitSavingsBps := ← word d 189 2, buybackBps := ← word d 191 2
    baseUnitSavingsAccount := key d 193
    custodyPool := if d.size >= 264 then key d 225 else systemProgram
    custodyPrincipal := principal, custodyMode := mode, rehandoffPending := pending == 1
    buybackRemainderBps := packed % 10000
    externalSurplusRemainderBps := packed / 10000 % 10000
    auctionSplitRemainderBps := packed / 100000000 }

/-- Write the selected generation, zeroing legacy padding and preserving
extension bytes. Like Rust, the serializer checks the three carry digits.
The custody mode byte is checked by the reader. -/
def Config.serialize (c : Config) (old : ByteArray) : Option ByteArray := do
  let off ← carryOffset old.size
  guard ([c.coinMint, c.marketSlab, c.percolatorProgram, c.squadsMultisig, c.metadaoFutarchy,
    c.baseUnitSavingsAccount, c.custodyPool].all (·.size == 32))
  guard (c.reservedFloor <= max128 && c.custodyPrincipal <= max64 &&
    [c.surplusBuyBurnBps, c.baseUnitSavingsBps, c.buybackBps].all (· < 65536) &&
    [c.buybackRemainderBps, c.externalSurplusRemainderBps, c.auctionSplitRemainderBps].all (· < 10000))
  let packed := c.buybackRemainderBps + 10000 * (c.externalSurplusRemainderBps +
    10000 * c.auctionSplitRemainderBps)
  let d := configDisc ++ c.coinMint ++ c.marketSlab ++ c.percolatorProgram ++
    c.squadsMultisig ++ c.metadaoFutarchy ++ le c.surplusBuyBurnBps 2 ++
    (⟨#[c.market0Domain,c.configBump,c.authorityBump]⟩ : ByteArray) ++ le c.reservedFloor 16 ++
    le c.baseUnitSavingsBps 2 ++ le c.buybackBps 2 ++ c.baseUnitSavingsAccount
  let d := if old.size >= 264 then d ++ c.custodyPool else d
  let d := if old.size >= 272 then ((d ++ le c.custodyPrincipal 8).push c.custodyMode).push
    (if c.rehandoffPending then 1 else 0) else d
  guard (d.size == off)
  return d ++ le packed 5 ++ zeros (min old.size 272 - (off+5)) ++ old.extract 272 old.size

def validateExitConfig (d : ByteArray) : Bool :=
  if d.size == 200 then d.extract 0 8 == configDisc else (Config.deserialize d).isSome

def maxBids := 32
structure BookLayout where
  header : Nat
  slotSize : Nat
  deriving BEq

def BookLayout.size (l : BookLayout) := l.header + maxBids * l.slotSize
def BookLayout.slotOff (l : BookLayout) (i : Nat) := l.header + i * l.slotSize
def BookLayout.hasCancelClock (l : BookLayout) : Bool := l.slotSize >= 178

def current : BookLayout := ⟨300,178⟩
def preCutoff : BookLayout := ⟨292,178⟩
def legacyBidFee : BookLayout := ⟨292,162⟩
def legacyHolding : BookLayout := ⟨284,162⟩
def initial : BookLayout := ⟨252,162⟩
def exitLayouts := [preCutoff, legacyBidFee, legacyHolding, initial]

structure BookHeader where
  config : ByteArray
  coinMint : ByteArray
  collateralMint : ByteArray
  coinEscrow : ByteArray
  settlementUsd : ByteArray
  coinSink : ByteArray
  holding : ByteArray
  reserveNum : Nat
  reserveDen : Nat
  roundLength : Nat
  roundEnd : Nat
  bidFee : Nat
  sinkCutoffSlot : Nat
  state : UInt8
  sinkMode : UInt8
  bookBump : UInt8
  escrowBump : UInt8
  deriving BEq

def decodeBookHeader (d : ByteArray) (l : BookLayout) : Option BookHeader := do
  guard ((l == current || exitLayouts.contains l) && d.size >= l.size && d.extract 0 8 == bookDisc)
  let fee ← if l.header >= 292 then word d 284 8 else some 0
  let cutoff ← if l.header >= 300 then word d 292 8 else some max64
  return {
    config := key d 8, coinMint := key d 40, collateralMint := key d 72
    coinEscrow := key d 104, settlementUsd := key d 136, coinSink := key d 168
    holding := if l.header >= 284 then key d 252 else systemProgram
    reserveNum := ← word d 200 16, reserveDen := ← word d 216 16
    roundLength := ← word d 232 8, roundEnd := ← word d 240 8
    bidFee := fee, sinkCutoffSlot := cutoff, state := ← d[248]?, sinkMode := ← d[249]?
    bookBump := ← d[250]?, escrowBump := ← d[251]? }

def loadBookHeader (d : ByteArray) := decodeBookHeader d current

def loadExitBookHeader (d : ByteArray) : Option (BookHeader × BookLayout) := do
  let l ← if d.size >= current.size then some current else exitLayouts.find? (·.size == d.size)
  return (← decodeBookHeader d l, l)

structure Slot where
  occupied : UInt8
  settled : UInt8
  bidder : ByteArray
  usdDest : ByteArray
  coinAta : ByteArray
  coin : Nat
  usdc : Nat
  usdOwed : Nat
  coinRefund : Nat
  placeSlot : Nat
  placeRoundEnd : Nat
  deriving BEq

/-- Offsets 162 and 170 exist only in clocked slots. -/
def readSlot (d : ByteArray) (l : BookLayout) (i : Nat) : Option Slot := do
  guard (i < maxBids && (l == current || exitLayouts.contains l) && d.size >= l.size)
  let o := l.slotOff i
  let placed ← if l.hasCancelClock then word d (o+162) 8 else some 0
  let deadline ← if l.hasCancelClock then word d (o+170) 8 else some 0
  return ⟨← d[o]?, ← d[o+1]?, key d (o+2), key d (o+34), key d (o+66),
    ← word d (o+98) 16, ← word d (o+114) 16, ← word d (o+130) 16, ← word d (o+146) 16,
    placed, deadline⟩

structure Runtime where
  program : ByteArray
  find : ByteArray → List ByteArray → ByteArray × UInt8
  create : ByteArray → List ByteArray → Option ByteArray
  executable : ByteArray → Bool := fun _ => false
  -- External v16 ABI for tag 21 only. Never infer engine offsets from a slab.
  assetLayout : Option (AccountWire.Slots × Nat) := none

structure Plan where
  writes : List Account := []
  creation : Option Creation := none
  calls : List Call := []

def createPdaRobust := LegacyBallot.createPda

def configSeeds (market multisig coin percolator : ByteArray) :=
  ["twap_config".toUTF8, market, multisig, coin, percolator]
def authoritySeeds (cfg : ByteArray) := ["market-0-twap".toUTF8, cfg]
def bookSeeds (cfg : ByteArray) := ["twap_book".toUTF8, cfg]
def escrowSeeds (cfg : ByteArray) := ["twap_book_escrow".toUTF8, cfg]
private def signed (seeds : List ByteArray) (bump : UInt8) := seeds ++ [⟨#[bump]⟩]

def squadsDefaultVault (r : Runtime) (ms : ByteArray) :=
  (r.find Setup.TWAP.squadsProgram ["multisig".toUTF8, ms, "vault".toUTF8, le 0 1]).1

def requireSquadsVault (r : Runtime) (vault : Account) (c : Config) : Bool :=
  vault.signer && vault.key == squadsDefaultVault r c.squadsMultisig

private def governed (r : Runtime) (vault cfg : Account) : Option Config := do
  guard (cfg.owner == r.program)
  let c ← Config.deserialize cfg.data
  guard (requireSquadsVault r vault c)
  return c

private def initPlan (r : Runtime) (payer account system : Account) (seeds : List ByteArray)
    (data : ByteArray) : Option Plan := do
  guard (system.key == systemProgram && payer.signer && account.writable &&
    account.owner == systemProgram && account.data.size == 0)
  let (address,bump) := r.find r.program seeds
  guard (address == account.key)
  return { writes := [{account with owner := r.program, data}]
           creation := some ⟨payer.key,address,r.program,data.size,signed seeds bump⟩ }

def processInitConfig (r : Runtime) (accounts : List Account) (data : ByteArray) : Option Plan := do
  let payer :: coin :: market :: cfg :: ms :: dao :: perc :: system :: _ := accounts | none
  guard (data.size == 0 && Setup.TWAP.initAuthorityGate ms.owner ms.data dao.key perc.key)
  let seeds := configSeeds market.key ms.key coin.key perc.key
  let (address,configBump) := r.find r.program seeds
  let (_,authorityBump) := r.find r.program (authoritySeeds address)
  let c : Config := { coinMint := coin.key, marketSlab := market.key, percolatorProgram := perc.key
                      squadsMultisig := ms.key, metadaoFutarchy := dao.key, configBump, authorityBump }
  initPlan r payer cfg system seeds (← c.serialize (zeros 272))

/-- Classic SPL Token Account::unpack. All three COption tags are u32.
The shutdown path permits frozen accounts through this reader and leaves
transfer eligibility to SPL. Every other caller checks Initialized. -/
structure Token where
  mint : ByteArray
  owner : ByteArray
  amount : Nat
  state : UInt8
  delegate : Bool
  delegated : Nat
  closeAuthority : Bool

def unpackToken (d : ByteArray) : Option Token := do
  guard (d.size == 165)
  let delegate ← word d 72 4
  let state ← d[108]?
  let native ← word d 109 4
  let close ← word d 129 4
  guard (delegate <= 1 && native <= 1 && close <= 1 && (state == 1 || state == 2))
  return ⟨key d 0,key d 32,← word d 64 8,state,delegate == 1,← word d 121 8,close == 1⟩

private def liveToken (a : Account) : Option Token := do
  guard (a.owner == tokenProgram)
  let t ← unpackToken a.data
  guard (t.state == 1)
  return t

def Token.clean (t : Token) := !t.delegate && t.delegated == 0 && !t.closeAuthority

def loadCoinSink (a : Account) (mint : ByteArray) : Option Token := do
  let t ← liveToken a
  guard (t.mint == mint)
  return t

def validateCoinSinkConfiguration (a : Account) (mint : ByteArray) : Option Unit := do
  guard (← loadCoinSink a mint).clean

def validateCleanOwnerTokenAccount (a : Account) (owner mint : ByteArray) : Option Unit := do
  let t ← loadCoinSink a mint
  guard (t.clean && t.owner == owner)

private def save (a : Account) (data : ByteArray) : Option Plan := do
  guard a.writable
  return { writes := [{a with data}] }

def processReconfigure (r : Runtime) (accounts : List Account) (data : ByteArray) : Option Plan := do
  let vault :: cfg :: _ := accounts | none
  guard (data.size == 2)
  let c ← governed r vault cfg
  let bps ← word data 0 2
  guard (bps + c.baseUnitSavingsBps <= 10000)
  let next := { c with surplusBuyBurnBps := bps, auctionSplitRemainderBps := 0 }
  save cfg (← next.serialize cfg.data)

def processSetReservedFloor (r : Runtime) (accounts : List Account) (data : ByteArray) :
    Option Plan := do
  let vault :: cfg :: _ := accounts | none
  guard (data.size == 16)
  let c ← governed r vault cfg
  let floor ← word data 0 16
  guard (c.reservedFloor == max128 || (floor >= c.reservedFloor && floor != max128))
  save cfg (← Config.serialize { c with reservedFloor := floor } cfg.data)

def processSetEconomics (r : Runtime) (accounts : List Account) (data : ByteArray) :
    Option Plan := do
  let vault :: cfg :: savings :: _ := accounts | none
  guard (data.size == 4)
  let c ← governed r vault cfg
  let bps ← word data 0 2
  let buyback ← word data 2 2
  guard (bps + c.surplusBuyBurnBps <= 10000 && buyback <= 10000)
  if bps > 0 then
    guard (savings.key != systemProgram)
    let t ← liveToken savings
    let auth ← r.create r.program (signed (authoritySeeds cfg.key) c.authorityBump)
    guard (t.clean && t.owner == auth)
  let next := { c with
    baseUnitSavingsBps := bps, buybackBps := buyback
    baseUnitSavingsAccount := savings.key, auctionSplitRemainderBps := 0 }
  save cfg (← next.serialize cfg.data)

private def selectSink (mode : UInt8) (cutoff : Nat) (extra : List Account)
    (mint escrow settlement holding : ByteArray) : Option (ByteArray × Nat) := do
  if mode == 0 then return (systemProgram,max64)
  let sink :: _ := extra | none
  guard (mode == 1 && ![escrow,settlement,holding].contains sink.key)
  validateCoinSinkConfiguration sink mint
  return (sink.key,cutoff)

private def controlledBook (r : Runtime) (vault cfg book : Account) : Option BookHeader := do
  let _ ← governed r vault cfg
  guard (book.owner == r.program)
  let b ← loadBookHeader book.data
  guard (b.config == cfg.key)
  return b

def processSetReserve (r : Runtime) (accounts : List Account) (data : ByteArray) : Option Plan := do
  let v :: cfg :: book :: _ := accounts | none
  guard (data.size == 32 && (← word data 16 16) != 0)
  let _ ← controlledBook r v cfg book
  save book (patch book.data 200 data)

def processSetBidFee (r : Runtime) (accounts : List Account) (data : ByteArray) : Option Plan := do
  let v :: cfg :: book :: _ := accounts | none
  let b ← controlledBook r v cfg book
  guard (data.size == 8 && (← word data 0 8) <= b.bidFee)
  save book (patch book.data 284 data)

def processSetCoinSink (r : Runtime) (accounts : List Account) (data : ByteArray) : Option Plan := do
  let v :: cfg :: book :: extra := accounts | none
  guard (data.size == 1 || data.size == 9)
  let mode ← data[0]?
  let cutoff ← if data.size == 9 then word data 1 8 else some max64
  let b ← controlledBook r v cfg book
  let (sink,limit) ← selectSink mode cutoff extra b.coinMint b.coinEscrow b.settlementUsd b.holding
  let d := patch (patch book.data 168 sink) 249 ⟨#[mode]⟩
  save book (patch d 292 (le limit 8))

def processInitBook (r : Runtime) (now : UInt64) (accounts : List Account) (data : ByteArray) :
    Option Plan := do
  let vault :: cfg :: book :: escrow :: ce :: su :: holding :: coin :: collateral :: system :: extra :=
    accounts | none
  guard (data.size == 49 || data.size == 57)
  let duration ← word data 32 8
  let mode ← data[40]?
  let cutoff ← if data.size == 57 then word data 49 8 else some max64
  let deadline := now.toNat + duration
  guard ((← word data 16 16) != 0 && duration > 0 && 2*duration <= max64 && deadline <= max64)
  let c ← governed r vault cfg
  let (expected,eb) := r.find r.program (escrowSeeds cfg.key)
  guard (coin.key == c.coinMint && escrow.key == expected)
  let ct ← loadCoinSink ce coin.key
  let st ← loadCoinSink su collateral.key
  guard ([ct,st].all (fun t => t.owner == expected && t.amount == 0 && !t.closeAuthority))
  let auth ← r.create r.program (signed (authoritySeeds cfg.key) c.authorityBump)
  let ht ← loadCoinSink holding collateral.key
  guard (ht.owner == auth && !ht.closeAuthority)
  let (sink,limit) ← selectSink mode cutoff extra coin.key ce.key su.key holding.key
  guard (limit >= deadline)
  let seeds := bookSeeds cfg.key
  let (_,bb) := r.find r.program seeds
  let head := bookDisc ++ cfg.key ++ coin.key ++ collateral.key ++ ce.key ++ su.key ++ sink ++
    data.extract 0 40 ++ le deadline 8 ++ (⟨#[0,mode,bb,eb]⟩ : ByteArray) ++ holding.key ++
    data.extract 41 49 ++ le limit 8
  guard (head.size == current.header)
  initPlan r vault book system seeds (head ++ zeros (current.size-current.header))

private def tokenCall (tag : UInt8) (src dst auth : Account) (amount : Nat)
    (signerSeeds : List ByteArray) : Call :=
  ⟨tokenProgram,[(src.key,false,true),(dst.key,false,true),(auth.key,true,false)],
    (⟨#[tag]⟩ : ByteArray) ++ le amount 8,signerSeeds⟩

private def whenPositive (src dst auth : Account) (amount : Nat)
    (seeds : List ByteArray) : Option (List Call) := do
  guard (amount <= max64)
  return if amount == 0 then [] else [tokenCall 3 src dst auth amount seeds]

def processShutdown (r : Runtime) (accounts : List Account) (data : ByteArray) : Option Plan := do
  let vault :: cfg :: auth :: holding :: dest :: token :: _ := accounts | none
  guard (data.size == 0 && token.key == tokenProgram)
  let c ← governed r vault cfg
  let seeds := signed (authoritySeeds cfg.key) c.authorityBump
  guard (r.create r.program seeds == some auth.key)
  let h ← unpackToken holding.data
  let t ← unpackToken dest.data
  guard (h.owner == auth.key && h.mint == t.mint)
  return { calls := ← whenPositive holding dest auth h.amount seeds }

private def checkEscrow (r : Runtime) (cfg book escrow ce : Account) (b : BookHeader) :
    Option (List ByteArray) := do
  guard (cfg.owner == r.program && book.owner == r.program && book.writable)
  guard (b.config == cfg.key && ce.key == b.coinEscrow)
  let seeds := signed (escrowSeeds cfg.key) b.escrowBump
  guard (r.create r.program seeds == some escrow.key)
  return seeds

private def clearSlot (d : ByteArray) (l : BookLayout) (i : Nat) :=
  patch d (l.slotOff i) (zeros l.slotSize)

def processClaim (r : Runtime) (now : UInt64) (accounts : List Account) (data : ByteArray) :
    Option Plan := do
  let cranker :: cfg :: book :: escrow :: su :: ce :: usd :: coin :: token :: _ := accounts | none
  guard (data.size == 1 && cranker.signer && token.key == tokenProgram && validateExitConfig cfg.data)
  let i ← word data 0 1
  let (b,l) ← loadExitBookHeader book.data
  let seeds ← checkEscrow r cfg book escrow ce b
  guard (su.key == b.settlementUsd)
  let s ← readSlot book.data l i
  guard (s.occupied == 1 && s.settled == 1)
  validateCleanOwnerTokenAccount usd s.bidder b.collateralMint
  validateCleanOwnerTokenAccount coin s.bidder b.coinMint
  let payout ← whenPositive su usd escrow s.usdOwed seeds
  let refund ← whenPositive ce coin escrow s.coinRefund seeds
  let mut d := clearSlot book.data l i
  if !(List.range maxBids).any (fun j => d[l.slotOff j]? == some 1) then
    d := patch d 248 (le 0 1)
    d := patch d 240 (le (min max64 (now.toNat + b.roundLength)) 8)
  return { writes := [{book with data := d}], calls := payout ++ refund }

def processCancelBid (r : Runtime) (now : UInt64) (accounts : List Account) (data : ByteArray) :
    Option Plan := do
  let bidder :: cfg :: book :: escrow :: ce :: coin :: token :: _ := accounts | none
  guard (bidder.signer && token.key == tokenProgram && validateExitConfig cfg.data)
  let (b,l) ← loadExitBookHeader book.data
  guard (data.size == (if l.hasCancelClock then 49 else 1))
  let i ← word data 0 1
  let seeds ← checkEscrow r cfg book escrow ce b
  let s ← readSlot book.data l i
  guard (s.occupied == 1 && s.settled == 0 && s.bidder == bidder.key)
  if l.hasCancelClock then
    let expected := le s.placeSlot 8 ++ le s.placeRoundEnd 8 ++ le s.coin 16 ++ le s.usdc 16
    guard (data.extract 1 49 == expected && s.placeSlot + 2*b.roundLength <= now.toNat)
  validateCleanOwnerTokenAccount coin bidder.key b.coinMint
  let calls ← whenPositive ce coin escrow s.coin seeds
  return { writes := [{book with data := clearSlot book.data l i}], calls }

def ataProgram : ByteArray :=
  ⟨#[140,151,37,143,78,36,137,241,187,61,16,41,20,142,13,131,
     11,90,19,153,218,255,16,132,4,142,123,216,219,233,248,89]⟩

def canonicalTokenAccount (r : Runtime) (owner mint : ByteArray) :=
  (r.find ataProgram [owner,tokenProgram,mint]).1

private def bidderToken (r : Runtime) (a : Account) (bidder mint : ByteArray) : Option Token := do
  guard (a.key == canonicalTokenAccount r bidder mint)
  let t ← loadCoinSink a mint
  guard (t.owner == bidder)
  return t

/-- First free slot, or first weakest live slot on ties. Reject duplicate
bidders even when their existing slot follows a hole. -/
def targetSlot (d bidder : ByteArray) (coin usd : Nat) : Option (Nat × Option Slot) := do
  let mut free : Option Nat := none
  for i in [0:maxBids] do
    let o := current.slotOff i
    let occupied ← d[o]?
    guard (occupied != 1 || key d (o+2) != bidder)
    if occupied == 0 && free.isNone then free := some i
  if let some i := free then return (i,none)
  let mut weakest := 0
  let mut w ← readSlot d current 0
  for i in [1:maxBids] do
    let s ← readSlot d current i
    if Auction.cmpBid s.coin s.usdc w.coin w.usdc == .lt then
      weakest := i
      w := s
  guard (Auction.cmpBid coin usd w.coin w.usdc == .gt)
  return (weakest,some w)

def processPlaceBid (r : Runtime) (now : UInt64) (accounts : List Account) (data : ByteArray) :
    Option Plan := do
  let bidder :: cfg :: book :: escrow :: ce :: src :: dest :: coin :: collateral :: token :: extra :=
    accounts | none
  guard (data.size == 32 && bidder.signer && token.key == tokenProgram)
  let amount ← word data 0 16
  let usd ← word data 16 16
  guard (amount > 0 && usd > 0 && usd <= max64)
  let c ← Config.deserialize cfg.data
  let b ← loadBookHeader book.data
  let seeds ← checkEscrow r cfg book escrow ce b
  guard (b.state == 0 && now.toNat < b.roundEnd && coin.key == b.coinMint &&
    coin.key == c.coinMint && collateral.key == b.collateralMint)
  let t ← bidderToken r src bidder.key coin.key
  guard (t.amount >= amount + b.bidFee)
  let _ ← bidderToken r dest bidder.key collateral.key
  let (i,evicted) ← targetSlot book.data bidder.key amount usd
  let mut calls := []
  if let some old := evicted then
    let refund :: _ := extra | none
    validateCleanOwnerTokenAccount refund old.bidder coin.key
    guard (old.coin <= max64)
    calls := [tokenCall 3 ce refund escrow old.coin seeds]
  if b.bidFee > 0 then calls := calls ++ [tokenCall 8 src coin bidder b.bidFee []]
  calls := calls ++ [tokenCall 3 src ce bidder amount []]
  let slot := le 1 2 ++ bidder.key ++ dest.key ++ src.key ++ data ++ zeros 32 ++
    le now.toNat 8 ++ le b.roundEnd 8
  guard (slot.size == current.slotSize)
  let d := patch book.data (current.slotOff i) slot
  return { writes := [{book with data := d}], calls }

private def marketControl (r : Runtime) (accounts : List Account) :
    Option (Account × (ByteArray → Call)) := do
  let [vault,cfg,authority,slab,program] := accounts | none
  let c ← governed r vault cfg
  guard (slab.key == c.marketSlab && slab.owner == program.key &&
    program.key == c.percolatorProgram && r.executable program.key)
  let seeds := signed (authoritySeeds cfg.key) c.authorityBump
  guard (r.create r.program seeds == some authority.key)
  let metas := [(authority.key,true,false),(slab.key,false,true)]
  return (slab,fun d => ⟨program.key,metas,d,seeds⟩)

/-- Tag 18. Reduce or maintain the trade fee and zero both backing policies. -/
def processSetMarketFees (r : Runtime) (accounts : List Account) (data : ByteArray) :
    Option Plan := do
  guard (data.size == 16 && data.extract 8 16 == zeros 8)
  let (slab,call) ← marketControl r accounts
  let .ok fee := AccountWire.readTradeFeeBaseBps slab.data | none
  guard ((← word data 0 8) <= fee)
  return { calls := [call (le 55 1 ++ data.extract 0 8),
    call (le 51 1 ++ le 0 2 ++ zeros 4),call (le 51 1 ++ le 1 2 ++ zeros 4)] }

/-- Tag 21 binds the current nonzero asset-0 market ID locally. Percolator
checks recovery eligibility, price and clock when processing tag 69. -/
def processRestartAsset0 (r : Runtime) (accounts : List Account) (data : ByteArray) :
    Option Plan := do
  guard (data.size == 24)
  let (slab,call) ← marketControl r accounts
  let (slots,off) ← r.assetLayout
  let .ok market := AccountWire.readAssetMarketId slab.data slots 0 off | none
  guard (market != 0 && market == (← word data 16 8))
  return { calls := [call (le 69 1 ++ le 0 2 ++ data.extract 0 16)] }

/-- Restricted dispatcher for setup, policy, bid and release instructions.
Other tags, including auction execution (8) and insurance operations, are
outside this module's scope. Individual handlers consume tag-free bodies. -/
def processInstruction (r : Runtime) (now : UInt64) (accounts : List Account)
    (instruction : ByteArray) : Option Plan := do
  let tag ← (instruction[0]? : Option UInt8)
  let data := instruction.extract 1 instruction.size
  match tag with
  | 0 => processInitConfig r accounts data
  | 2 => processReconfigure r accounts data
  | 4 => processSetReservedFloor r accounts data
  | 5 => processInitBook r now accounts data
  | 6 => processSetReserve r accounts data
  | 7 => processPlaceBid r now accounts data
  | 9 => processClaim r now accounts data
  | 10 => processSetCoinSink r accounts data
  | 11 => processShutdown r accounts data
  | 12 => processSetBidFee r accounts data
  | 13 => processCancelBid r now accounts data
  | 14 => processSetEconomics r accounts data
  | 18 => processSetMarketFees r accounts data
  | 21 => processRestartAsset0 r accounts data
  | _ => none

end DecisionGov.TwapWire
