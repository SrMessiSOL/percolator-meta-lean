import DecisionGov.ControllerWire
import DecisionGov.Rewards

/-!
Account codecs and identity checks for residual-distributor/src/lib.rs at
d1a147c. Keys and counters are lossless little-endian Nat values. Encoders
check field widths, write into an existing buffer and preserve unknown suffixes.
Solana PDA derivation and the engine portfolio-ID offset are external inputs.
Malformed or truncated input returns none instead of a Rust error code.
-/
set_option autoImplicit false
namespace DecisionGov.RewardWire
open MetaWire ControllerWire
abbrev Snapshot := AccountWire.PortfolioRewardSnapshot
abbrev Counters := Accounting.RewardCounters

def readU128 (d : ByteArray) (off : Nat) := word d off 16
def pk (d : ByteArray) (off : Nat) := word d off 32
def takeU64 (d : ByteArray) := MetaWire.takeU64 d
def takeU16 (d : ByteArray) : Option (Nat × ByteArray) := do
  return (← word d 0 2, d.extract 2 d.size)
def takePubkey (d : ByteArray) : Option (Nat × ByteArray) := do
  return (← pk d 0, d.extract 32 d.size)

def validateSubledgerPosition (d : ByteArray) : Bool :=
  let withdrawn := d[88]?.getD 2
  let terminal := d[98]?.getD 0
  d.extract 0 8 == "SUBPOS01".toUTF8 && withdrawn <= 1 && terminal <= 1 &&
    (terminal != 1 || (withdrawn == 1 && word d 72 8 == some 0))

def readSubledgerPrincipal (d : ByteArray) : Option (Nat × Bool) := do
  guard (validateSubledgerPosition d)
  return (← word d 72 8, d[88]? == some 1)

def readTerminalReturnSnapshot (d : ByteArray) : Option (Option (Nat × Option Nat)) := do
  guard (validateSubledgerPosition d)
  if d[98]? != some 1 then return none
  let principal ← word d 80 8
  guard (principal != 0)
  let encoded ← word d 99 5
  return some (principal, if encoded == 0 then none else some (encoded - 1))

def readSubledgerStartSlot (d : ByteArray) := word d 89 8

def readPortfolioResidual (d : ByteArray) : Option (Nat × Nat × Nat) := do
  return (← readU128 d 228, ← readU128 d 196, ← readU128 d 212)

def readPortfolioFundingFlow (d : ByteArray) : Option (Nat × Nat × Nat × Nat) := do
  return (← readU128 d 244, ← readU128 d 260, ← readU128 d 276, ← readU128 d 292)

private def emit (d : ByteArray) (width n : Nat) : Option ByteArray := do
  guard (n < 2^(8 * width))
  return d ++ le n width

private def nine (d : ByteArray) (off : Nat) := (List.range 9).mapM fun i => pk d (off + i*32)
private def writeNine (d : ByteArray) (keys : List Nat) :=
  (List.range 9).foldlM (fun buf i => emit buf 32 (keys[i]?.getD 0)) d
private def blank (n : Nat) := ByteArray.mk (Array.replicate n 0)

structure Config where
  coinMint : Nat := 0
  distributionProgram : Nat := 0
  distributionConfig : Nat := 0
  percolatorProgram : Nat := 0
  totalSupply : Nat := 0
  feeSupportBps : Nat := 0
  emissionEndSlot : Nat := 0
  totalPoints : Nat := 0
  isSealed : Nat := 0
  bump : Nat := 0
  insuranceBps : Nat := 0
  insuranceTotalPoints : Nat := 0
  subledgerProgram : Nat := 0
  subledgerPool : Nat := 0
  marketGroup : Nat := 0
  frozenTotalPoints : Nat := 0
  frozenInsuranceTotalPoints : Nat := 0
  freezeSlot : Nat := 0
  vault : Nat := 0
  finalizeWindow : Nat := 0
  backingPool : Nat := 0
  backingBps : Nat := 0
  lpBps : Nat := 0
  lpTotalPoints : Nat := 0
  traderTotalPoints : Nat := 0
  frozenLpTotalPoints : Nat := 0
  frozenTraderTotalPoints : Nat := 0
  extraMarketCount : Nat := 0
  extraMarkets : List Nat := []
  fundingPayerBps : Nat := 0
  reservedFundingPayerBps : Nat := 0
  fundingPayerTotalPoints : Nat := 0
  reservedFundingPayerTotalPoints : Nat := 0
  frozenFundingPayerTotalPoints : Nat := 0
  reservedFrozenFundingPayerTotalPoints : Nat := 0
  epochAuthority : Nat := 0
  epochId : Nat := 0
  emissionStartSlot : Nat := 0
  rewardSupplyMode : Nat := 0
  configKind : Nat := 0
  extraInsurancePools : List Nat := []
  extraBackingPools : List Nat := []
  deriving BEq

namespace Config
def legacySize := 823
def size := 1449

def deserialize (d : ByteArray) : Option Config := do
  let legacy := d.size == legacySize
  guard ((legacy || d.size >= size) && d.extract 0 8 == "RDCONFG1".toUTF8)
  let x : Config := {
    coinMint := ← word d 8 32
    distributionProgram := ← word d 40 32
    distributionConfig := ← word d 72 32
    percolatorProgram := ← word d 104 32
    totalSupply := ← word d 136 8
    feeSupportBps := ← word d 144 2
    emissionEndSlot := ← word d 146 8
    totalPoints := ← word d 154 16
    isSealed := ← word d 170 1
    bump := ← word d 171 1
    insuranceBps := ← word d 172 2
    insuranceTotalPoints := ← word d 174 16
    subledgerProgram := ← word d 190 32
    subledgerPool := ← word d 222 32
    marketGroup := ← word d 254 32
    frozenTotalPoints := ← word d 286 16
    frozenInsuranceTotalPoints := ← word d 302 16
    freezeSlot := ← word d 318 8
    vault := ← word d 326 32
    finalizeWindow := ← word d 358 8
    backingPool := ← word d 366 32
    backingBps := ← word d 398 2
    lpBps := ← word d 400 2
    lpTotalPoints := ← word d 402 16
    traderTotalPoints := ← word d 418 16
    frozenLpTotalPoints := ← word d 434 16
    frozenTraderTotalPoints := ← word d 450 16
    extraMarketCount := ← word d 466 1
    extraMarkets := ← nine d 467
    fundingPayerBps := ← word d 755 2
    reservedFundingPayerBps := ← word d 757 2
    fundingPayerTotalPoints := ← word d 759 16
    reservedFundingPayerTotalPoints := ← word d 775 16
    frozenFundingPayerTotalPoints := ← word d 791 16
    reservedFrozenFundingPayerTotalPoints := ← word d 807 16
    epochAuthority := ← (if legacy then some 0 else word d 823 32)
    epochId := ← (if legacy then some 0 else word d 855 8)
    emissionStartSlot := ← (if legacy then some 0 else word d 863 8)
    rewardSupplyMode := ← (if legacy then some 0 else word d 871 1)
    configKind := ← (if legacy then some 0 else word d 872 1)
    extraInsurancePools := ← (if legacy then some [] else nine d 873)
    extraBackingPools := ← (if legacy then some [] else nine d 1161)
  }
  guard (x.configKind <= 1 && x.rewardSupplyMode <= 1 && x.extraMarketCount <= 9 &&
    (x.configKind != 0 || x.rewardSupplyMode == 0) &&
    (x.configKind != 1 || x.epochAuthority != 0))
  return x

def serialize (x : Config) (into : ByteArray := blank size) : Option ByteArray := do
  guard (into.size == legacySize || into.size >= size)
  let mut d := "RDCONFG1".toUTF8
  d ← emit d 32 x.coinMint
  d ← emit d 32 x.distributionProgram
  d ← emit d 32 x.distributionConfig
  d ← emit d 32 x.percolatorProgram
  d ← emit d 8 x.totalSupply
  d ← emit d 2 x.feeSupportBps
  d ← emit d 8 x.emissionEndSlot
  d ← emit d 16 x.totalPoints
  d ← emit d 1 x.isSealed
  d ← emit d 1 x.bump
  d ← emit d 2 x.insuranceBps
  d ← emit d 16 x.insuranceTotalPoints
  d ← emit d 32 x.subledgerProgram
  d ← emit d 32 x.subledgerPool
  d ← emit d 32 x.marketGroup
  d ← emit d 16 x.frozenTotalPoints
  d ← emit d 16 x.frozenInsuranceTotalPoints
  d ← emit d 8 x.freezeSlot
  d ← emit d 32 x.vault
  d ← emit d 8 x.finalizeWindow
  d ← emit d 32 x.backingPool
  d ← emit d 2 x.backingBps
  d ← emit d 2 x.lpBps
  d ← emit d 16 x.lpTotalPoints
  d ← emit d 16 x.traderTotalPoints
  d ← emit d 16 x.frozenLpTotalPoints
  d ← emit d 16 x.frozenTraderTotalPoints
  d ← emit d 1 x.extraMarketCount
  d ← writeNine d x.extraMarkets
  d ← emit d 2 x.fundingPayerBps
  d ← emit d 2 x.reservedFundingPayerBps
  d ← emit d 16 x.fundingPayerTotalPoints
  d ← emit d 16 x.reservedFundingPayerTotalPoints
  d ← emit d 16 x.frozenFundingPayerTotalPoints
  d ← emit d 16 x.reservedFrozenFundingPayerTotalPoints
  if into.size == legacySize then return d
  d ← emit d 32 x.epochAuthority
  d ← emit d 8 x.epochId
  d ← emit d 8 x.emissionStartSlot
  d ← emit d 1 x.rewardSupplyMode
  d ← emit d 1 x.configKind
  d ← writeNine d x.extraInsurancePools
  d ← writeNine d x.extraBackingPools
  return d ++ into.extract size into.size

def marketAllowed (c : Config) (market : Nat) : Bool :=
  market != 0 && (market == c.marketGroup || (c.extraMarkets.take c.extraMarketCount).contains market)

def marketIndex (c : Config) (market : Nat) : Option Nat := do
  if market != 0 && market == c.marketGroup then return 0
  let active := c.extraMarkets.take c.extraMarketCount
  let idx := active.idxOf market
  guard (idx < active.length && idx < 255)
  return idx + 1

def marketAt (c : Config) (i : Nat) : Option Nat := do
  guard (i <= c.extraMarketCount)
  let market ← if i == 0 then some c.marketGroup else c.extraMarkets[i-1]?
  guard (market != 0)
  return market

def poolAllowed (c : Config) (cohort pool : Nat) : Bool :=
  let ok := fun (primary : Nat) (extras : List Nat) =>
    pool != 0 && (primary == pool || (extras.take c.extraMarketCount).contains pool)
  match cohort with
  | 0 => ok c.subledgerPool c.extraInsurancePools
  | 1 => ok c.backingPool c.extraBackingPools
  | _ => false

/-- A pure lens for the mutable Rust reference, including the reserved fallback. -/
def cohortPointsMut (c : Config) (cohort : Nat) : Nat × (Nat → Config) :=
  match cohort with
  | 0 => (c.insuranceTotalPoints, fun n => { c with insuranceTotalPoints := n })
  | 1 => (c.totalPoints, fun n => { c with totalPoints := n })
  | 2 => (c.lpTotalPoints, fun n => { c with lpTotalPoints := n })
  | 3 => (c.traderTotalPoints, fun n => { c with traderTotalPoints := n })
  | 4 => (c.fundingPayerTotalPoints, fun n => { c with fundingPayerTotalPoints := n })
  | _ => (c.reservedFundingPayerTotalPoints, fun n => { c with reservedFundingPayerTotalPoints := n })

def frozenCohortPoints (c : Config) : Nat → Nat
  | 0 => c.frozenInsuranceTotalPoints
  | 1 => c.frozenTotalPoints
  | 2 => c.frozenLpTotalPoints
  | 3 => c.frozenTraderTotalPoints
  | 4 => c.frozenFundingPayerTotalPoints
  | _ => 0
end Config

structure Stake where
  config : Nat := 0
  owner : Nat := 0
  backingLedger : Nat := 0
  recipient : Nat := 0
  residualSnap : Nat := 0
  earningsSnap : Nat := 0
  startSlot : Nat := 0
  points : Nat := 0
  bump : Nat := 0
  cohort : Nat := 0
  eligibleAccum : Nat := 0
  claimed : Bool := false
  portfolioMarketIndex : Nat := 0
  portfolioId : Nat := 0
  deriving BEq

namespace Stake
def legacySize := 211
def indexedSize := 212
def size := 220

def deserialize (d : ByteArray) : Option Stake := do
  guard (d.size >= legacySize && d.extract 0 8 == "RDSTAKE1".toUTF8)
  return {
    config := ← word d 8 32
    owner := ← word d 40 32
    backingLedger := ← word d 72 32
    recipient := ← word d 104 32
    residualSnap := ← word d 136 16
    earningsSnap := ← word d 152 16
    startSlot := ← word d 168 8
    points := ← word d 176 16
    bump := ← word d 192 1
    cohort := ← word d 193 1
    eligibleAccum := ← word d 194 16
    claimed := (← word d 210 1) != 0
    portfolioMarketIndex := (word d 211 1).getD 0
    portfolioId := (word d 212 8).getD 0
  }

def serialize (x : Stake) (into : ByteArray := blank size) : Option ByteArray := do
  guard (into.size >= legacySize)
  let mut d := "RDSTAKE1".toUTF8
  d ← emit d 32 x.config
  d ← emit d 32 x.owner
  d ← emit d 32 x.backingLedger
  d ← emit d 32 x.recipient
  d ← emit d 16 x.residualSnap
  d ← emit d 16 x.earningsSnap
  d ← emit d 8 x.startSlot
  d ← emit d 16 x.points
  d ← emit d 1 x.bump
  d ← emit d 1 x.cohort
  d ← emit d 16 x.eligibleAccum
  d ← emit d 1 (if x.claimed then 1 else 0)
  if into.size >= indexedSize then d ← emit d 1 x.portfolioMarketIndex
  if into.size >= size then d ← emit d 8 x.portfolioId
  return d ++ into.extract d.size into.size
end Stake

structure PortfolioArchive where
  percolatorProgram : Nat
  market : Nat
  owner : Nat
  portfolio : Nat
  counters : Counters
  generation : Nat
  portfolioId : Nat
  deriving BEq

namespace PortfolioArchive
def size := 264

def empty (program market owner portfolio : Nat) : PortfolioArchive :=
  ⟨program,market,owner,portfolio,⟨0,0,0,⟨0,0⟩,⟨0,0⟩⟩,0,0⟩

def deserialize (d : ByteArray) : Option PortfolioArchive := do
  guard (d.size == size && d.extract 0 8 == "RDARCH01".toUTF8)
  let counters : Counters := ⟨← readU128 d 136, ← readU128 d 152, ← readU128 d 168,
    ⟨← readU128 d 184, ← readU128 d 216⟩, ⟨← readU128 d 200, ← readU128 d 232⟩⟩
  return ⟨← pk d 8, ← pk d 40, ← pk d 72, ← pk d 104, counters, ← word d 248 8, ← word d 256 8⟩

def serialize (a : PortfolioArchive) : Option ByteArray := do
  let r := a.counters
  let keys := [a.percolatorProgram, a.market, a.owner, a.portfolio]
  let counters := [r.crystallized, r.spent, r.received, r.fundingPaid.long, r.fundingReceived.long,
    r.fundingPaid.short, r.fundingReceived.short]
  let d ← keys.foldlM (fun d k => emit d 32 k) "RDARCH01".toUTF8
  let d ← counters.foldlM (fun d n => emit d 16 n) d
  emit (← emit d 8 a.generation) 8 a.portfolioId

def validateIdentity (a : PortfolioArchive) (program market owner portfolio : Nat) : Bool :=
  a.percolatorProgram == program && a.market == market && a.owner == owner && a.portfolio == portfolio

private def sum (x y : Nat) : Option Nat := do
  guard (x+y <= Rewards.max128)
  return x+y

private def merge (a : PortfolioArchive) (live : Snapshot) : Option Counters := do
  guard (a.validateIdentity a.percolatorProgram live.marketGroup live.owner live.portfolio &&
    (a.generation == 0 || live.portfolioId > a.portfolioId))
  let x := a.counters
  let y := live.counters
  return ⟨← sum x.crystallized y.crystallized, ← sum x.spent y.spent, ← sum x.received y.received,
    ⟨← sum x.fundingPaid.long y.fundingPaid.long, ← sum x.fundingPaid.short y.fundingPaid.short⟩,
    ⟨← sum x.fundingReceived.long y.fundingReceived.long,
      ← sum x.fundingReceived.short y.fundingReceived.short⟩⟩

/-- Cleanup may archive ID zero only for the first generation. -/
def addLive (a : PortfolioArchive) (live : Snapshot) : Option PortfolioArchive := do
  guard (a.generation < Rewards.max64 && live.portfolioId <= Rewards.max64)
  let counters ← a.merge live
  return { a with counters, generation := a.generation + 1, portfolioId := live.portfolioId }

def totalsWithLive (a : PortfolioArchive) (live : Option Snapshot) : Option Snapshot := do
  let some s := live | return ⟨a.market, a.portfolio, a.owner, a.portfolioId, a.counters⟩
  guard (s.portfolioId != 0 && s.portfolioId <= Rewards.max64)
  return { s with counters := ← a.merge s }
end PortfolioArchive

def configSeeds (mint : Nat) : Seeds := ["rd_config".toUTF8, le mint 32]
def stakeSeeds (config owner linked : Nat) (family : UInt8) : Seeds :=
  ["rd_stake".toUTF8, le config 32, le owner 32, le linked 32, ByteArray.mk #[family]]

private def archiveSeeds (program market owner portfolio : Nat) : Seeds :=
  ["rd_portfolio_archive".toUTF8, le program 32, le market 32, le owner 32, le portfolio 32]

def portfolioArchiveAddress (pd : Pda) (program market owner portfolio : Nat) :=
  pd.find (archiveSeeds program market owner portfolio) residualProgram

private def key (a : Info) := (pk (raw a.key) 0).getD 0

def readLivePortfolioSnapshot (c : Config) (portfolio owner : Nat) (data : ByteArray)
    (idOffset : Nat) : Option Snapshot := do
  let s ← (AccountWire.readPortfolioRewardSnapshot data portfolio idOffset).toOption
  guard (s.owner == owner && c.marketAllowed s.marketGroup)
  return s

def archiveForIdentity (pd : Pda) (account : Info) (program market owner portfolio : Nat) :
    Option (PortfolioArchive × UInt8 × Bool) := do
  let (expected,bump) := portfolioArchiveAddress pd program market owner portfolio
  guard (account.key == expected)
  if account.data.size == 0 then
    guard (account.owner == systemProgram)
    return (PortfolioArchive.empty program market owner portfolio, bump, false)
  guard (account.owner == residualProgram)
  let a ← PortfolioArchive.deserialize account.data
  guard (a.validateIdentity program market owner portfolio)
  return (a,bump,true)

def retiredMarketAddress (pd : Pda) (program market : Nat) :=
  (ControllerWire.retiredMarketAddress pd (keyOfNat program) (keyOfNat market)).1

def marketIsRetired (pd : Pda) (c : Config) (market : Nat) (marker : Info) : Option Bool := do
  let (retired,_) ← retiredMarketMarkerState pd marker (keyOfNat c.percolatorProgram) (keyOfNat market)
  return retired

private def existing (pd : Pda) (c : Config) (owner : Nat) (port account : Info) :
    Option PortfolioArchive := do
  let a ← PortfolioArchive.deserialize account.data
  guard (c.marketAllowed a.market)
  let (_,_,true) ← archiveForIdentity pd account c.percolatorProgram a.market owner (key port) | none
  return a

/-- When an address has been reused, a bound stake may still identify the
    earlier archived incarnation. Only a newer live ID may extend the totals. -/
def portfolioTotals (pd : Pda) (idOffset : Nat) (c : Config) (owner : Nat)
    (expected : Option Nat) (port account : Info) (bound : Option Nat) (retired : Bool) :
    Option Snapshot := do
  guard (expected != some 0)
  let matchesId := fun n => expected.isNone || expected == some n
  let program := c.percolatorProgram
  if let some m := bound then
    guard (c.marketAllowed m)
    let (a,_,present) ← archiveForIdentity pd account program m owner (key port)
    if !retired && port.data.size != 0 && port.owner == keyOfNat program then
      let s ← (AccountWire.readPortfolioRewardSnapshot port.data (key port) idOffset).toOption
      if s.owner == owner && s.marketGroup == m && matchesId s.portfolioId then
        return ← a.totalsWithLive (some s)
    guard (present && matchesId a.portfolioId)
    return ← a.totalsWithLive none
  if port.data.size != 0 then
    guard (port.owner == keyOfNat program)
    let s ← readLivePortfolioSnapshot c (key port) owner port.data idOffset
    let (a,_,_) ← archiveForIdentity pd account program s.marketGroup owner (key port)
    if !matchesId s.portfolioId then
      guard (a.generation != 0 && matchesId a.portfolioId)
      return ← a.totalsWithLive none
    return ← a.totalsWithLive (some s)
  let a ← existing pd c owner port account
  guard (matchesId a.portfolioId)
  a.totalsWithLive none

def portfolioMarketForStake (pd : Pda) (idOffset : Nat) (c : Config) (size : Nat)
    (stake : Stake) (port account marker : Info) : Option Nat := do
  if size >= Stake.indexedSize then return ← c.marketAt stake.portfolioMarketIndex
  if port.data.size != 0 && port.owner == keyOfNat c.percolatorProgram then
    if let some s := readLivePortfolioSnapshot c (key port) stake.owner port.data idOffset then
      return s.marketGroup
  if account.data.size == 0 then
    for i in [:min (c.extraMarketCount + 1) 10] do
      if let some m := c.marketAt i then
        if marker.key == retiredMarketAddress pd c.percolatorProgram m then return m
    return ← none
  return (← existing pd c stake.owner port account).market

/-- System program transfer, allocate and assign as ordered CPI requests.
    The payer signs directly. The distributor signs only for the target PDA. -/
def createPda (payer target : Info) (seeds : Seeds) (size rent : UInt64) : Plan :=
  let transfer : Plan := if target.lamports < rent then
    [.cpi ⟨systemProgram, [⟨payer.key,true,true⟩, ⟨target.key,false,true⟩],
      le 2 4 ++ le (rent - target.lamports).toNat 8⟩ []] else []
  let signer : V16.AccountMeta := ⟨target.key,true,true⟩
  transfer ++ [.cpi ⟨systemProgram,[signer],le 8 4 ++ le size.toNat 8⟩ [seeds],
    .cpi ⟨systemProgram,[signer],le 1 4 ++ raw residualProgram⟩ [seeds]]

structure Write where
  calls : Plan
  target : V16.Pubkey
  data : ByteArray

def archivePortfolio (pd : Pda) (idOffset : Nat) (rent : UInt64)
    (accounts : List Info) (data : ByteArray) : Option Write := do
  let [payer,ctrl,gov,account,m,port,p,sys] := accounts | none
  guard (data.size == 0 && payer.signer && payer.writable && ctrl.signer && account.writable &&
    sys.key == systemProgram && port.owner == p.key)
  let _ ← controllerBump pd gov ctrl m p
  let live ← (AccountWire.readPortfolioRewardSnapshotForCleanup port.data (key port) idOffset).toOption
  guard (live.marketGroup == key m)
  let (a,bump,present) ← archiveForIdentity pd account (key p) (key m) live.owner (key port)
  let seeds := archiveSeeds (key p) (key m) live.owner (key port) ++ [ByteArray.mk #[bump]]
  let calls := if present then [] else createPda payer account seeds 264 rent
  return ⟨calls,account.key,← (← a.addLive live).serialize⟩

-- D1str1but1on11111111111111111111111111111111
def distributionProgram : V16.Pubkey :=
  ⟨#[178, 133, 201, 252, 128, 244, 47, 114, 116, 105, 248, 89, 133, 7, 9, 112, 78, 43, 119, 249, 225, 188, 143, 109, 50, 170, 75, 17, 0, 0, 0, 0], by decide⟩

private def validMint (a : Info) : Bool :=
  a.owner == tokenProgram && a.data.size == 82 && a.data[45]? == some 1 &&
    (word a.data 0 4).getD 2 <= 1 && (word a.data 46 4).getD 2 <= 1

private def validVault (vault mint config : Info) : Bool :=
  let d := vault.data
  vault.owner == tokenProgram && d.size == 165 && d[108]? == some 1 &&
    d.extract 0 32 == raw mint.key && d.extract 32 64 == raw config.key &&
    word d 72 4 == some 0 && word d 109 4 == some 0 &&
    word d 121 8 == some 0 && word d 129 4 == some 0

private def writeConfig (payer config : Info) (seeds : Seeds) (bump : UInt8) (rent : UInt64)
    (value : Config) : Option Write := do
  let calls := createPda payer config (seeds ++ [ByteArray.mk #[bump]]) 1449 rent
  return ⟨calls,config.key,← ({ value with bump := bump.toNat } : Config).serialize⟩

/-- Legacy init accepts the four fee tails of 0, 2, 4 or 6 bytes. -/
def init (pd : Pda) (rent : UInt64) (accounts : List Info) (d : ByteArray) : Option Write := do
  let payer::mint::dist::dc::p::sub::cfg::_sys::auth::_ := accounts | none
  let supply ← word d 0 8
  let finish ← word d 8 8
  let insurance ← word d 16 2
  let backing ← word d 18 2
  let lp ← word d 20 2
  let window ← word d 22 8
  let ip ← pk d 30
  let bp ← pk d 62
  let market ← pk d 94
  let count ← word d 126 1
  guard (count <= 9 && payer.signer && supply > 0 && window > 0 && finish + window <= Rewards.max64)
  let extras ← (List.range count).mapM fun i => pk d (127 + i*32)
  guard (extras.all (fun m => m != 0 && m != market) && extras.eraseDups.length == count)
  let off := 127 + count * 32
  guard ([0,2,4,6].contains (d.size - off))
  let fee := (word d off 2).getD 80
  let funding := (word d (off+2) 2).getD 0 + (word d (off+4) 2).getD 0
  let bps := insurance + backing + lp + funding
  guard (fee <= 10000 && bps <= 10000 && (insurance == 0 || ip != 0) &&
    (backing == 0 || bp != 0) && (ip == 0 || ip != bp) &&
    (market != 0 || (lp == 0 && bps == 10000 && funding == 0)))
  let seeds := configSeeds (key mint)
  let (expected,bump) := pd.find seeds residualProgram
  let ds := ["dist_config".toUTF8, raw mint.key, raw expected, le 1000000 8]
  guard (cfg.key == expected && cfg.data.size == 0 && dist.key == distributionProgram &&
    (pd.find ds dist.key).1 == dc.key && validMint mint && auth.signer &&
    word mint.data 0 4 == some 1 && mint.data.extract 4 36 == raw auth.key)
  writeConfig payer cfg seeds bump rent {
    coinMint := key mint, distributionProgram := key dist, distributionConfig := key dc
    percolatorProgram := key p, totalSupply := supply, feeSupportBps := fee
    emissionEndSlot := finish, insuranceBps := insurance, subledgerProgram := key sub
    subledgerPool := ip, marketGroup := market, finalizeWindow := window, backingPool := bp
    backingBps := backing, lpBps := lp, extraMarketCount := count, extraMarkets := extras
    fundingPayerBps := funding
  }

def initRewardEpoch (pd : Pda) (rent now : UInt64) (accounts : List Info) (d : ByteArray) :
    Option Write := do
  let payer::auth::mint::p::sub::cfg::vault::sys::_ := accounts | none
  let epoch ← word d 0 8
  let start ← word d 8 8
  let finish ← word d 16 8
  let supply ← word d 24 8
  let insurance ← word d 32 2
  let backing ← word d 34 2
  let lp ← word d 36 2
  let funding ← word d 38 2
  let window ← word d 40 8
  let fee ← word d 48 2
  let count ← word d 50 1
  guard (payer.signer && auth.signer && auth.key != systemProgram && sys.key == systemProgram &&
    count > 0 && count <= 6 && window > 0 && fee <= 10000 && finish > start &&
    finish + window <= Rewards.max64 && now.toNat <= start &&
    insurance + backing + lp + funding <= 10000 && d.size == 51 + count*96)
  let column := fun off => (List.range count).mapM fun i => pk d (off + i*96)
  let markets ← column 51
  let ips ← column 83
  let bps ← column 115
  let pools := (ips ++ bps).filter (· != 0)
  guard (!markets.contains 0 && markets.eraseDups.length == count &&
    pools.eraseDups.length == pools.length && (insurance == 0 || ips.any (· != 0)) &&
    (backing == 0 || bps.any (· != 0)))
  let seeds := ["rd_epoch".toUTF8, raw auth.key, raw mint.key, le epoch 8]
  let (expected,bump) := pd.find seeds residualProgram
  guard (cfg.key == expected && cfg.data.size == 0 && validMint mint && validVault vault mint cfg)
  writeConfig payer cfg seeds bump rent {
    coinMint := key mint, distributionProgram := (pk (raw distributionProgram) 0).getD 0
    percolatorProgram := key p, totalSupply := supply, feeSupportBps := fee
    emissionEndSlot := finish, insuranceBps := insurance, subledgerProgram := key sub
    subledgerPool := ← ips.head?, marketGroup := ← markets.head?, finalizeWindow := window
    backingPool := ← bps.head?, backingBps := backing, lpBps := lp, extraMarketCount := count-1
    extraMarkets := markets.drop 1, extraInsurancePools := ips.drop 1, extraBackingPools := bps.drop 1
    fundingPayerBps := funding, epochAuthority := key auth, epochId := epoch
    emissionStartSlot := start, configKind := 1, vault := key vault
    rewardSupplyMode := if supply == 0 then 1 else 0
  }

/-- Dispatch only. Four reward lifecycle handlers are explicit requests for
    the caller, without claiming to have checked their accounts or run a CPI. -/
inductive Request where
  | write (result : Write)
  | registerStart (accounts : List Info) (body : ByteArray)
  | crystallize (accounts : List Info)
  | freeze (accounts : List Info)
  | claim (accounts : List Info)

def processInstruction (pd : Pda) (rent : UInt64 → UInt64) (now : UInt64) (idOffset : Nat)
    (accounts : List Info) (data : ByteArray) : Option Request := do
  let tag : UInt8 ← data[0]?
  let body := data.extract 1 data.size
  match tag with
  | 0 => return .write (← init pd (rent 1449) accounts body)
  | 1 => return .registerStart accounts body
  | 2 => return .crystallize accounts
  | 4 => return .freeze accounts
  | 5 => return .claim accounts
  | 6 => return .write (← initRewardEpoch pd (rent 1449) now accounts body)
  | 7 => return .write (← archivePortfolio pd idOffset (rent 264) accounts body)
  | _ => none

end DecisionGov.RewardWire
