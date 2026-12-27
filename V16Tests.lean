import DecisionGov.V16

/-!
Vectors for twap/src/percolator_v16.rs at d1a147cc. Test raw bytes separately
from the ordered Solana account metadata before message compilation.
-/
set_option autoImplicit false
namespace DecisionGov.V16Tests
open V16

private def key (v : UInt8) : Pubkey := Vector.replicate 32 v
private def nextKey : Pubkey := Vector.ofFn fun i => i.val.toUInt8
private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
private def keyBytes := (List.range 32).map Nat.toUInt8
private def raw : Amount := 0x100f0e0d0c0b0a090807060504030201
private def rawBytes := (List.range' 1 16).map Nat.toUInt8
private def slot : UInt64 := 0x1817161514131211
private def slotBytes := (List.range' 17 8).map Nat.toUInt8

#guard (amountOfNat (2^128)).isNone
#guard (amountOfNat (2^128 - 1)).map Fin.val == some (2^128 - 1)
#guard pushU16 (bytes [8]) 0xfedc == bytes [8, 220, 254]
#guard pushU64 (bytes [8]) slot == bytes (8 :: slotBytes)
#guard pushU128 (bytes [8]) raw == bytes (8 :: rawBytes)
#guard pushU128 ByteArray.empty 0xffffffffffffffffffffffffffffffff == bytes (List.replicate 16 255)

-- The source checks the sum for overflow before dividing by two.
private def fees := HlPostDiscountFees.symmetricPostDiscount
private def tooHigh : HlPostDiscountFees := ⟨0xffffffffffffffff, 1⟩
#guard HlPostDiscountFees.basePerps == ⟨4_500, 1_500⟩
#guard HlPostDiscountFees.basePerps.symmetricMilliBps == some 3_000
#guard fees == ⟨2_500, 2_500⟩
#guard fees.symmetricBpsCeiling == some 3
#guard fees.symmetricBpsFloor == some 2
#guard HlPostDiscountFees.symmetricMilliBps ⟨0xffffffffffffffff, 0⟩ == some 0x7fffffffffffffff
#guard HlPostDiscountFees.symmetricBpsCeiling ⟨1_000, 1_001⟩ == some 1
#guard tooHigh.symmetricMilliBps.isNone && tooHigh.symmetricBpsCeiling.isNone &&
  tooHigh.symmetricBpsFloor.isNone

-- A fixed vector for the default configuration at an initial price of 100,000,000.
private def initial := InitMarketConfig.defaultPermissionless 100_000_000
private def expected : ByteArray := ⟨#[
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 224, 98, 0, 0,
  0, 0, 0, 0, 225, 245, 5, 0, 0, 0, 0, 87, 2, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88, 2, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 244, 1, 0, 0, 0,
  0, 0, 0, 244, 1, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0,
  0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 16, 159, 75, 179, 21, 7, 201, 123, 206,
  151, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0,
  0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 128, 150, 152, 0, 0,
  0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0,
  0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
#guard encodeInitMarket initial == expected

-- Distinct octets throughout the entire 219-byte output detect field reordering.
private def alternating : InitMarketConfig := ⟨
  0x201,
  0xa09080706050403,
  0x1211100f0e0d0c0b,
  0x1a19181716151413,
  0x2a292827262524232221201f1e1d1c1b,
  0x3a393837363534333231302f2e2d2c2b,
  0x4241403f3e3d3c3b,
  0x4a49484746454443,
  0x5251504f4e4d4c4b,
  0x5a59585756555453,
  0x6261605f5e5d5c5b,
  0x7271706f6e6d6c6b6a69686766656463,
  0x8281807f7e7d7c7b7a79787776757473,
  0x8a89888786858483,
  0x9291908f8e8d8c8b,
  0x9a99989796959493,
  0xa2a1a09f9e9d9c9b,
  0xaaa9a8a7a6a5a4a3,
  0xb2b1b0afaeadacab,
  0xbab9b8b7b6b5b4b3,
  0xcac9c8c7c6c5c4c3c2c1c0bfbebdbcbb,
  0xdad9d8d7d6d5d4d3d2d1d0cfcecdcccb⟩
#guard encodeInitMarket alternating == bytes ((List.range 219).map Nat.toUInt8)

#guard encodeTopUpInsurance raw == bytes (9 :: rawBytes)
#guard encodeTopUpBackingBucket 255 raw slot == bytes ([24, 255] ++ rawBytes ++ slotBytes)
#guard encodeUpdateAuthority nextKey == bytes (32 :: keyBytes)
#guard encodeUpdateAssetAuthority 0xabcd 4 nextKey == bytes ([65, 205, 171, 4] ++ keyBytes)
#guard encodeUpdateInsurancePolicy 1_000 true slot == bytes ([33, 232, 3, 1] ++ slotBytes)
#guard encodeUpdateInsurancePolicy 0 false 0 == bytes (33 :: List.replicate 11 0)
#guard encodeUpdateBackingFeePolicy 7 1234 2000 == bytes [51, 7, 210, 4, 208, 7]
#guard encodeUpdateFeeRedirectPolicy 2000 == bytes [58, 208, 7]
#guard encodeUpdateTradeFeePolicy slot == bytes (55 :: slotBytes)
#guard encodeUpdateMarketInitFeePolicy raw == bytes (59 :: rawBytes)
#guard encodeWithdrawBackingBucket 12 raw == bytes ([50, 12] ++ rawBytes)
#guard encodeWithdrawInsurance raw == bytes (41 :: rawBytes)
#guard encodeWithdrawInsuranceDomain 128 raw == bytes ([57, 128] ++ rawBytes)
#guard encodeSyncBackingDomainLedger 241 == bytes [53, 241]
#guard encodeSyncInsuranceLedger == bytes [54]

-- Each metadata triple is (key, signer, writable). Top-ups omit the vault authority.
private def p := key 1
private def m := key 2
private def auth := key 3
private def admin := key 4
private def a : PercolatorAccounts := ⟨p, m, auth, key 5, key 6, key 7, key 8⟩
private def w : WithdrawInsuranceAccounts := ⟨p, auth, m, key 9, key 6, key 7, key 8⟩
private def ledger : AccountMeta := ⟨key 10, false, true⟩
private def fund : List AccountMeta :=
  [⟨auth, true, false⟩, ⟨m, false, true⟩, ⟨key 5, false, true⟩,
   ⟨key 6, false, true⟩, ⟨key 8, false, false⟩]
private def redeem : List AccountMeta :=
  [⟨auth, true, false⟩, ⟨m, false, true⟩, ⟨key 9, false, true⟩,
   ⟨key 6, false, true⟩, ⟨key 7, false, false⟩, ⟨key 8, false, false⟩]
private def rotate : List AccountMeta :=
  [⟨auth, true, false⟩, ⟨nextKey, true, false⟩, ⟨m, false, true⟩]
private def adminKeys : List AccountMeta := [⟨admin, true, false⟩, ⟨m, false, true⟩]
private def insKeys : List AccountMeta := [⟨auth, true, false⟩, ⟨m, false, true⟩]

#guard initMarketIx ⟨p, admin, m, key 11⟩ initial ==
  ⟨p, adminKeys ++ [⟨key 11, false, false⟩], expected⟩
#guard topUpInsuranceIx a none raw == ⟨p, fund, encodeTopUpInsurance raw⟩
#guard topUpInsuranceIx a (some (key 10)) raw == ⟨p, fund ++ [ledger], encodeTopUpInsurance raw⟩
#guard topUpBackingBucketIx a (some (key 10)) 2 raw slot ==
  ⟨p, fund ++ [ledger], encodeTopUpBackingBucket 2 raw slot⟩
#guard withdrawInsuranceIx w none raw == ⟨p, redeem, encodeWithdrawInsurance raw⟩
#guard withdrawInsuranceIx w (some (key 10)) raw ==
  ⟨p, redeem ++ [ledger], encodeWithdrawInsurance raw⟩
#guard withdrawInsuranceDomainIx w (some (key 10)) 3 raw ==
  ⟨p, redeem ++ [ledger], encodeWithdrawInsuranceDomain 3 raw⟩
#guard updateAuthorityIx p auth nextKey m == ⟨p, rotate, encodeUpdateAuthority nextKey⟩
#guard updateAssetAuthorityIx p auth nextKey m 7 2 ==
  ⟨p, rotate, encodeUpdateAssetAuthority 7 2 nextKey⟩
#guard updateInsurancePolicyIx p admin m 432 true slot ==
  ⟨p, adminKeys, encodeUpdateInsurancePolicy 432 true slot⟩
#guard updateBackingFeePolicyIx p auth m 7 1234 2000 ==
  ⟨p, insKeys, encodeUpdateBackingFeePolicy 7 1234 2000⟩
#guard updateFeeRedirectPolicyIx p admin m 26 == ⟨p, adminKeys, encodeUpdateFeeRedirectPolicy 26⟩
#guard updateTradeFeePolicyIx p auth m 7 == ⟨p, insKeys, encodeUpdateTradeFeePolicy 7⟩
#guard updateMarketInitFeePolicyIx p admin m raw == ⟨p, adminKeys, encodeUpdateMarketInitFeePolicy raw⟩
#guard defaultHlTradeFeePolicyIx p auth m == ⟨p, insKeys, encodeUpdateTradeFeePolicy 2⟩
#guard hlPostDiscountSymmetricTradeFeePolicyIx p auth m fees ==
  some ⟨p, insKeys, encodeUpdateTradeFeePolicy 2⟩
#guard (hlPostDiscountSymmetricTradeFeePolicyIx p auth m tooHigh).isNone
#guard defaultPermissionlessMarketInitFeeIx p admin m ==
  ⟨p, adminKeys, encodeUpdateMarketInitFeePolicy 1_000_000_000⟩
#guard defaultMarket0FeeCaptureIxs p admin m auth [] ==
  [⟨p, adminKeys, bytes [58, 208, 7]⟩]
#guard defaultMarket0FeeCaptureIxs p admin m auth [(7, 9), (2, 8), (7, 5)] ==
  [⟨p, adminKeys, bytes [58, 208, 7]⟩, ⟨p, insKeys, bytes [51, 7, 9, 0, 208, 7]⟩,
   ⟨p, insKeys, bytes [51, 2, 8, 0, 208, 7]⟩, ⟨p, insKeys, bytes [51, 7, 5, 0, 208, 7]⟩]

end DecisionGov.V16Tests
