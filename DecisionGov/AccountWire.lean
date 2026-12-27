import DecisionGov.Accounting
import DecisionGov.MetaWire

/-!
Read-only v16 account decoders for aeyakovenko/percolator-meta at d1a147c,
percolator-accounting/src/lib.rs. The caller authenticates the account owner
and supplies the actual address. Public keys are lossless little-endian Nat
values. External Rust size_of!/offset_of! results are explicit trusted inputs,
never read from the slab. Market offsets are relative to the group at byte
464. Engine offsets include all nested fields relative to the engine slot.
-/
set_option autoImplicit false
namespace DecisionGov.AccountWire

inductive ReadError where
  | invalidHeader | invalidAsset | invalidAccounting | truncated
  deriving Repr, BEq, DecidableEq

abbrev Read := Except ReadError

def bytes (data : ByteArray) (offset width : Nat) : Read ByteArray := do
  if offset + width ≥ 2^64 || offset + width > data.size then throw .truncated
  return data.extract offset (offset + width)

private def number (d : ByteArray) (off width : Nat) : Read Nat := do
  let some n := MetaWire.word d off width | throw .truncated
  return n

def readU16 (d : ByteArray) (off : Nat) := number d off 2
def readU32 (d : ByteArray) (off : Nat) := number d off 4
def readU64 (d : ByteArray) (off : Nat) := number d off 8
def readU128 (d : ByteArray) (off : Nat) := number d off 16
private def pubkey (d : ByteArray) (off : Nat) := number d off 32

def validateHeader (d : ByteArray) (kind : UInt8) : Read Unit := do
  if (← readU64 d 0) != 0x5045524356313600 then throw .invalidHeader
  if (← readU16 d 8) != 16 then throw .invalidHeader
  if d[10]? != some kind then throw .invalidHeader

def validateMarket (d : ByteArray) := validateHeader d 1

structure PortfolioRewardSnapshot where
  marketGroup : Nat
  portfolio : Nat
  owner : Nat
  portfolioId : Nat
  counters : Accounting.RewardCounters
  deriving Repr, BEq

/-- The provenance bytes are pinned in residual-distributor/tests/e2e.rs,
    initialize_portfolio_header. Counter offsets come from the OFF_PORTFOLIO_*
    constants in residual-distributor/src/lib.rs. The absolute portfolio ID
    offset comes from percolator_prog::constants::PORTFOLIO_ID_OFF. -/
def readPortfolioRewardSnapshotInner (d : ByteArray) (portfolio idOffset : Nat)
    (cleanup : Bool) : Read PortfolioRewardSnapshot := do
  validateHeader d 2
  let market ← pubkey d 16
  let recorded ← pubkey d 48
  let recordedOwner ← pubkey d 80
  let version ← readU16 d 112
  let layout ← readU16 d 114
  let owner ← pubkey d 116
  let id ← readU64 d idOffset
  unless Accounting.validPortfolioProvenance portfolio recorded owner recordedOwner market
    id version layout cleanup do throw .invalidAccounting
  let loss ← readU128 d 196
  let spent ← readU128 d 212
  let received ← readU128 d 228
  let longPaid ← readU128 d 244
  let longReceived ← readU128 d 260
  let shortPaid ← readU128 d 276
  let shortReceived ← readU128 d 292
  return ⟨market, recorded, owner, id, ⟨loss, spent, received, ⟨longPaid, shortPaid⟩,
    ⟨longReceived, shortReceived⟩⟩⟩

def readPortfolioRewardSnapshot (d : ByteArray) (portfolio idOffset : Nat) :=
  readPortfolioRewardSnapshotInner d portfolio idOffset false

def readPortfolioRewardSnapshotForCleanup (d : ByteArray) (portfolio idOffset : Nat) :=
  readPortfolioRewardSnapshotInner d portfolio idOffset true

def groupOffset : Nat := 16 + 448

/-- Supply the engine's group-header size and Market<[u8;512]> stride,
    plus its offsets to config.max_market_slots and asset_slot_capacity. -/
structure Slots where
  headerSize : Nat
  stride : Nat
  configured : Nat
  capacity : Nat
  deriving Repr

def marketSlotCounts (d : ByteArray) (layout : Slots) : Read (Nat × Nat) := do
  let count ← readU32 d (groupOffset + layout.configured)
  let limit ← readU32 d (groupOffset + layout.capacity)
  let some counts := Accounting.marketSlotCounts count limit | throw .invalidAccounting
  return counts

def validateAsset (d : ByteArray) (layout : Slots) (index : Nat) : Read Unit := do
  let (count, capacity) ← marketSlotCounts d layout
  if index ≥ count || index ≥ capacity then throw .invalidAsset

def assetWrapperOffset (layout : Slots) (index : Nat) : Read Nat := do
  let off := groupOffset + layout.headerSize + index * layout.stride
  if off ≥ 2^64 then throw .truncated
  return off

def assetEngineOffset (layout : Slots) (index : Nat) : Read Nat := do
  let off := (← assetWrapperOffset layout index) + 512
  if off ≥ 2^64 then throw .truncated
  return off

private def engine (d : ByteArray) (layout : Slots) (index : Nat) : Read Nat := do
  validateMarket d
  validateAsset d layout index
  assetEngineOffset layout index

def readMarketAuthority (d : ByteArray) : Read Nat := do
  validateMarket d
  pubkey d 16

def readMaintenanceFeePerSlot (d : ByteArray) : Read Nat := do
  validateMarket d
  readU128 d 112

def readPermissionlessMarketInitFee (d : ByteArray) : Read Nat := do
  validateMarket d
  readU128 d 128

def readTradeFeeBaseBps (d : ByteArray) : Read Nat := do
  validateMarket d
  readU64 d 144

def readPermissionlessResolvePolicy (d : ByteArray) : Read (Nat × Nat) := do
  validateMarket d
  return (← readU64 d 152, ← readU64 d 160)

def permissionlessResolutionMatured (d : ByteArray) (currentSlotOff : Nat)
    (clockSlot : UInt64) : Read Bool := do
  validateMarket d
  let stale ← readU64 d 152
  if stale == 0 then return false
  let marketSlot ← readU64 d (groupOffset + currentSlotOff)
  let lastGood ← readU64 d 168
  return Accounting.permissionlessResolutionMatured stale lastGood marketSlot clockSlot.toNat

def allSecondaryAssetsRetired (d : ByteArray) (layout : Slots) : Read Bool := do
  validateMarket d
  let (count, capacity) ← marketSlotCounts d layout
  let free ← readU16 d 214
  let some result := Accounting.allSecondaryAssetsRetired count capacity free
    | throw .invalidAccounting
  return result

def marketIsResolvedAndEmpty (d : ByteArray) (modeOff capitalOff portfoliosOff : Nat) :
    Read Bool := do
  validateMarket d
  let mode ← number d (groupOffset + modeOff) 1
  let capital ← readU128 d (groupOffset + capitalOff)
  let portfolios ← readU64 d (groupOffset + portfoliosOff)
  return Accounting.marketIsResolvedAndEmpty mode capital portfolios

def marketIsLive (d : ByteArray) (modeOff : Nat) : Read Bool := do
  validateMarket d
  let some live := Accounting.marketIsLive (← number d (groupOffset + modeOff) 1)
    | throw .invalidAccounting
  return live

private def profileKey (d : ByteArray) (layout : Slots) (index offset : Nat) : Read Nat := do
  validateMarket d
  validateAsset d layout index
  pubkey d ((← assetWrapperOffset layout index) + offset)

def readAssetBackingAuthority (d : ByteArray) (layout : Slots) (index : Nat) :=
  profileKey d layout index 88

def readAssetInsuranceAuthority (d : ByteArray) (layout : Slots) (index : Nat) :=
  profileKey d layout index 24

def readAssetInsuranceOperator (d : ByteArray) (layout : Slots) (index : Nat) :=
  profileKey d layout index 56

def readAssetAdmin (d : ByteArray) (layout : Slots) (index : Nat) :=
  profileKey d layout index 368

def readAssetMarketId (d : ByteArray) (layout : Slots) (index marketIdOff : Nat) : Read Nat := do
  readU64 d ((← engine d layout index) + marketIdOff)

/-- Engine-relative offsets for each side. Use explicit fields so missing
    external layout information cannot be mistaken for offset zero. -/
structure SideOffsets where
  effectiveOI : Nat
  bNum : Nat
  bEpochStartNum : Nat
  lossWeight : Nat
  socialLossRemainderNum : Nat
  socialLossDustNum : Nat
  unallocatedLoss : Nat
  storedPositions : Nat
  staleAccounts : Nat
  mode : Nat
  pendingLossBarrier : Nat
  deriving Repr

def assetHasPositionOrLossState (d : ByteArray) (layout : Slots) (index : Nat)
    (sides : Accounting.Domains SideOffsets) : Read Bool := do
  let base ← engine d layout index
  let l := sides.long
  let r := sides.short
  -- Match Rust's short circuit order, including errors on truncated fields.
  for off in [l.effectiveOI,r.effectiveOI,l.bNum,r.bNum,l.bEpochStartNum,r.bEpochStartNum,
              l.lossWeight,r.lossWeight,l.socialLossRemainderNum,r.socialLossRemainderNum,
              l.socialLossDustNum,r.socialLossDustNum,l.unallocatedLoss,r.unallocatedLoss] do
    if (← readU128 d (base + off)) != 0 then return true
  for off in [l.storedPositions,r.storedPositions,l.staleAccounts,r.staleAccounts] do
    if (← readU64 d (base + off)) != 0 then return true
  let ml ← number d (base + l.mode) 1
  let mr ← number d (base + r.mode) 1
  let pl ← readU64 d (base + l.pendingLossBarrier)
  let pr ← readU64 d (base + r.pendingLossBarrier)
  return ml != 0 || mr != 0 || pl != 0 || pr != 0

structure BackingOffsets where
  principalNum : Nat
  earnings : Nat
  deriving Repr

def readAssetBackingBalances (d : ByteArray) (layout : Slots) (index scale : Nat)
    (off : Accounting.Domains BackingOffsets) :
    Read (Accounting.Domains Accounting.BackingDomainBalance) := do
  let base ← engine d layout index
  if scale == 0 || scale > Accounting.max128 then throw .invalidAccounting
  let bucket := fun (fields : BackingOffsets) => do
    let n ← readU128 d (base + fields.principalNum)
    if n % scale != 0 then throw .invalidAccounting
    pure (⟨n / scale, ← readU128 d (base + fields.earnings)⟩ : Accounting.BackingDomainBalance)
  return ⟨← bucket off.long, ← bucket off.short⟩

structure DomainOffsets where
  budget : Nat
  spent : Nat
  reservedNum : Nat
  deriving Repr

structure InsuranceOffsets where
  insurance : Nat
  vault : Nat
  globallyReserved : Nat
  domains : Accounting.Domains DomainOffsets
  scale : Nat
  deriving Repr

def readAssetInsuranceBalance (d : ByteArray) (layout : Slots) (index : Nat)
    (off : InsuranceOffsets) : Read Accounting.InsuranceAssetBalance := do
  let base ← engine d layout index
  let insurance ← readU128 d (groupOffset + off.insurance)
  let vault ← readU128 d (groupOffset + off.vault)
  let globallyReserved ← readU128 d (groupOffset + off.globallyReserved)
  let ledger := fun (f : DomainOffsets) => do
    let budget ← readU128 d (base + f.budget)
    let spent ← readU128 d (base + f.spent)
    if spent > budget then throw .invalidAccounting
    pure (⟨budget, spent, ← readU128 d (base + f.reservedNum)⟩ : Accounting.InsuranceLedger)
  let l ← ledger off.domains.long
  let r ← ledger off.domains.short
  let some b := Accounting.readAssetInsuranceBalance off.scale insurance vault globallyReserved ⟨l,r⟩
    | throw .invalidAccounting
  return b

def readAssetInsuranceRemaining (d : ByteArray) (layout : Slots) (index : Nat)
    (off : InsuranceOffsets) : Read Nat := do
  return (← readAssetInsuranceBalance d layout index off).remaining

end DecisionGov.AccountWire
