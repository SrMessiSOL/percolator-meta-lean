import DecisionGov.AccountWire

/-! Byte-level vectors for the v16 readers. Offsets outside the pinned wrapper
    and portfolio headers use explicitly synthetic layouts below. -/
set_option autoImplicit false
namespace DecisionGov.AccountWireTests
open AccountWire MetaWire

private def ok {α : Type} [BEq α] (actual : Read α) (expected : α) : Bool :=
  match actual with
  | .ok a => a == expected
  | .error _ => false

private def fails {α : Type} (actual : Read α) (expected : ReadError) : Bool :=
  match actual with
  | .error e => e == expected
  | .ok _ => false

private def header (kind : Nat) :=
  le 0x5045524356313600 8 ++ le 16 2 ++ le kind 1 ++ le 0 5

private def put (d : ByteArray) (off width value : Nat) :=
  d.extract 0 off ++ le value width ++ d.extract (off + width) d.size

private def sample := ByteArray.mk #[0x55, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
#guard ok (bytes sample 1 2) (ByteArray.mk #[1,2])
#guard ok (bytes sample 17 0) ByteArray.empty
#guard fails (bytes sample 18 0) .truncated
#guard fails (bytes sample (2^64-1) 1) .truncated
#guard ok (readU16 sample 1) 0x0201
#guard ok (readU32 sample 1) 0x04030201
#guard ok (readU64 sample 1) 0x0807060504030201
#guard ok (readU128 sample 1) 0x100f0e0d0c0b0a090807060504030201
#guard fails (readU128 sample 2) .truncated
#guard fails (validateMarket (le 0 7)) .truncated
#guard fails (validateMarket (le 0 8)) .invalidHeader
#guard fails (validateMarket ((header 1).extract 0 9)) .truncated
#guard fails (validateMarket ((header 1).extract 0 10)) .invalidHeader
#guard ok (validateMarket ((header 1).extract 0 11)) ()
#guard fails (validateMarket (header 2)) .invalidHeader
#guard fails (validateMarket (put (header 1) 8 2 15)) .invalidHeader

-- Source provenance and telemetry positions. Append the test-only portfolio
-- ID after the counters, supplying that offset explicitly to the reader.
private def account := 2^255 + 123
private def portfolio :=
  header 2 ++ le 13 32 ++ le account 32 ++ le 39 32 ++ le 1 2 ++ le 17 2 ++ le 39 32 ++
  le 0 48 ++ le 11 16 ++ le 12 16 ++ le 13 16 ++ le 14 16 ++ le 15 16 ++ le 16 16 ++
  le (2^127+17) 16 ++ le 4 8
private def snapshot : PortfolioRewardSnapshot :=
  ⟨13,account,39,4,⟨11,12,13,⟨14,16⟩,⟨15,2^127+17⟩⟩⟩
private def old := put portfolio 308 8 0
#guard ok (readPortfolioRewardSnapshot portfolio account 308) snapshot
#guard fails (readPortfolioRewardSnapshot portfolio 123 308) .invalidAccounting
#guard fails (readPortfolioRewardSnapshot portfolio account 309) .truncated
#guard fails (readPortfolioRewardSnapshot old account 308) .invalidAccounting
#guard ok (readPortfolioRewardSnapshotForCleanup old account 308) { snapshot with portfolioId := 0 }
#guard fails (readPortfolioRewardSnapshotForCleanup (put old 80 32 77) account 308) .invalidAccounting
#guard fails (readPortfolioRewardSnapshot (put portfolio 16 32 0) account 308) .invalidAccounting
#guard fails (readPortfolioRewardSnapshot (put portfolio 112 2 2) account 308) .invalidAccounting
#guard fails (readPortfolioRewardSnapshot (put portfolio 114 2 16) account 308) .invalidAccounting
#guard fails (readPortfolioRewardSnapshot (put portfolio 10 1 1) account 308) .invalidHeader

-- Test-only group and engine layout. No numeric engine offsets are assumed by
-- the production decoder. Two configured slots exercise the stride on index 1.
private def slots : Slots := ⟨128,1024,0,4⟩
private def wrapper1 := 464 + 128 + 1024
private def engine1 := wrapper1 + 512
private def market : ByteArray := Id.run do
  let mut d := header 1 ++ ByteArray.mk (Array.replicate (engine1 + 512 - 16) 0)
  for (off,width,value) in [
    (16,32,account),(112,16,2^126+5),(128,16,2^125+6),(144,8,301),
    (152,8,50),(160,8,20),(168,8,100),(214,2,1),
    (464,4,2),(468,4,3),(472,8,149),(480,1,0),
    (528,16,400),(544,16,350),(560,16,20),
    (wrapper1+24,32,51),(wrapper1+56,32,52),(wrapper1+88,32,53),(wrapper1+368,32,54),
    (engine1,8,2^63+7),(engine1+16,16,200),(engine1+32,16,20),(engine1+48,16,10001),
    (engine1+64,16,300),(engine1+80,16,100),(engine1+96,16,50000),
    (engine1+112,16,3000),(engine1+128,16,97),(engine1+144,16,2000),(engine1+160,16,99)] do
    d := put d off width value
  return d

#guard ok (readMarketAuthority market) account
#guard ok (readMaintenanceFeePerSlot market) (2^126+5)
#guard ok (readPermissionlessMarketInitFee market) (2^125+6)
#guard ok (readTradeFeeBaseBps market) 301
#guard ok (readPermissionlessResolvePolicy market) (50,20)
#guard fails (readPermissionlessResolvePolicy (market.extract 0 167)) .truncated
#guard ok (permissionlessResolutionMatured market 8 149) false
#guard ok (permissionlessResolutionMatured market 8 150) true
#guard ok (permissionlessResolutionMatured (put market 472 8 150) 8 149) true
#guard ok (permissionlessResolutionMatured (put (market.extract 0 160) 152 8 0) 8 150) false
#guard ok (marketSlotCounts market slots) (2,3)
#guard fails (marketSlotCounts (put market 464 4 0) slots) .invalidAccounting
#guard fails (marketSlotCounts (put market 464 4 4) slots) .invalidAccounting
#guard ok (allSecondaryAssetsRetired market slots) true
#guard ok (allSecondaryAssetsRetired (put market 214 2 0) slots) false
#guard fails (allSecondaryAssetsRetired (put market 214 2 2) slots) .invalidAccounting
#guard ok (marketIsLive market 16) true
#guard fails (marketIsLive (put market 480 1 2) 16) .invalidAccounting
#guard ok (marketIsResolvedAndEmpty market 16 24 40) false
#guard ok (marketIsResolvedAndEmpty (put market 480 1 1) 16 24 40) true
#guard ok (marketIsResolvedAndEmpty (put (put market 480 1 1) 504 8 1) 16 24 40) false
#guard ok (assetWrapperOffset slots 1) wrapper1
#guard ok (assetEngineOffset slots 1) engine1
#guard fails (assetWrapperOffset slots (2^64-1)) .truncated
#guard fails (assetEngineOffset {slots with headerSize := 2^64 - 465} 0) .truncated
#guard ok (readAssetInsuranceAuthority market slots 1) 51
#guard ok (readAssetInsuranceOperator market slots 1) 52
#guard ok (readAssetBackingAuthority market slots 1) 53
#guard ok (readAssetAdmin market slots 1) 54
#guard ok (readAssetMarketId market slots 1 0) (2^63+7)
#guard fails (readAssetAdmin market slots 2) .invalidAsset
#guard fails (readAssetAdmin (market.extract 0 (wrapper1+399)) slots 1) .truncated
#guard fails (readAssetAdmin portfolio slots 1) .invalidHeader

private def insurance : InsuranceOffsets := ⟨64,80,96,⟨⟨16,32,48⟩,⟨64,80,96⟩⟩,1000⟩
private def backing : Accounting.Domains BackingOffsets := ⟨⟨112,128⟩,⟨144,160⟩⟩
#guard ok (readAssetInsuranceBalance market slots 1 insurance) ⟨⟨⟨180,169⟩,⟨200,150⟩⟩,380,319⟩
#guard ok (readAssetInsuranceRemaining market slots 1 insurance) 380
#guard ok (readAssetInsuranceBalance (put market 544 16 250) slots 1 insurance)
  ⟨⟨⟨180,169⟩,⟨200,150⟩⟩,380,250⟩
#guard fails (readAssetInsuranceBalance (put market (engine1+32) 16 201) slots 1 insurance)
  .invalidAccounting
#guard fails (readAssetInsuranceRemaining (market.extract 0 (engine1+111)) slots 1 insurance) .truncated
#guard ok (readAssetBackingBalances market slots 1 1000 backing) ⟨⟨3,97⟩,⟨2,99⟩⟩
#guard fails (readAssetBackingBalances (put market (engine1+144) 16 2001) slots 1 1000 backing)
  .invalidAccounting

private def activity : Accounting.Domains SideOffsets :=
  ⟨⟨176,208,240,272,304,336,368,400,416,432,440⟩,
   ⟨192,224,256,288,320,352,384,408,424,433,448⟩⟩
#guard ok (assetHasPositionOrLossState market slots 1 activity) false
#guard [176,192,208,224,240,256,272,288,304,320,336,352,368,384,400,408,416,424,432,433,440,448].all
  (fun off => ok (assetHasPositionOrLossState (put market (engine1+off) 1 1) slots 1 activity) true)
#guard fails (assetHasPositionOrLossState (market.extract 0 (engine1+455)) slots 1 activity) .truncated
#guard ok (assetHasPositionOrLossState (put (market.extract 0 (engine1+192)) (engine1+176) 16 1)
  slots 1 activity) true

end DecisionGov.AccountWireTests
