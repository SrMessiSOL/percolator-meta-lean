import DecisionGov.Twap

/-!
Host instruction builders from aeyakovenko/percolator-meta at
d1a147cc36d3302fc2115d77a8adae7b4fa87241, twap/src/percolator_v16.rs.
The input types carry the Rust widths. Keys are already decoded, in wire
order. These records describe instructions before any message compilation,
account deduplication or signature checks. No chain access or execution.
-/
set_option autoImplicit false
namespace DecisionGov.V16

abbrev Pubkey := Vector UInt8 32
abbrev Amount := Fin (2^128)

/-- Checked input conversion for untyped callers. -/
def amountOfNat (a : Nat) : Option Amount :=
  if h : a < 2^128 then some ⟨a, h⟩ else none

def market0AssetIndex : UInt16 := 0
def assetAuthAdmin : UInt8 := 0
def assetAuthInsurance : UInt8 := 1
def assetAuthInsuranceOperator : UInt8 := 2
def assetAuthBackingBucket : UInt8 := 3
def assetAuthOracle : UInt8 := 4
def market0FeeShareBps : UInt16 := 2_000
def maxProtocolFeeAbs : Amount := 1_000_000_000_000_000_000_000_000_000_000_000_000
def hlFeeMilliBpsPerBps : UInt64 := 1_000
def hlBasePerpTakerFeeMilliBps : UInt64 := 4_500
def hlBasePerpMakerFeeMilliBps : UInt64 := 1_500
def hlBasePerpSymmetricFeeMilliBps : UInt64 := (hlBasePerpTakerFeeMilliBps + hlBasePerpMakerFeeMilliBps) / 2
def hlPostDiscountSymmetricFeeMilliBps : UInt64 := 2_500
def hlGeneralTradeFeeBps : UInt64 := 2
def ixInitMarket : UInt8 := 0
def ixTopUpInsurance : UInt8 := 9
def ixTopUpBackingBucket : UInt8 := 24
def ixUpdateAuthority : UInt8 := 32
def ixUpdateInsurancePolicy : UInt8 := 33
def ixWithdrawInsurance : UInt8 := 41
def ixUpdateBackingFeePolicy : UInt8 := 51
def ixWithdrawBackingBucket : UInt8 := 50
def ixSyncBackingDomainLedger : UInt8 := 53
def ixSyncInsuranceLedger : UInt8 := 54
def ixUpdateTradeFeePolicy : UInt8 := 55
def ixUpdateFeeRedirectPolicy : UInt8 := 58
def ixUpdateMarketInitFeePolicy : UInt8 := 59
def ixUpdateAssetAuthority : UInt8 := 65
def ixWithdrawInsuranceDomain : UInt8 := 57
def defaultInitMarketSlots : UInt16 := 1
def defaultHMin : UInt64 := 0
def defaultHMax : UInt64 := 6_480_000
def defaultMaintenanceMarginBps : UInt64 := Twap.defaultInitialMarginBps.toUInt64
def defaultMaxPriceMoveBpsPerSlot : UInt64 := 24
def defaultMaxTradingFeeBps : UInt64 := 100
def defaultMaxAbsFundingE9PerSlot : UInt64 := 1_000
def defaultMinFundingLifetimeSlots : UInt64 := 10_000_000
def defaultLiquidationFeeBps : UInt64 := 5
def defaultMaxAccountBSettlementChunks : UInt64 := 32
def defaultMaxBankruptCloseChunks : UInt64 := 32
def defaultMaxBankruptCloseLifetimeSlots : UInt64 := 1_000
def defaultPublicBChunkAtoms : Amount := 1

structure HlPostDiscountFees where
  takerMilliBps : UInt64
  makerMilliBps : UInt64
  deriving Repr, BEq

namespace HlPostDiscountFees

def basePerps : HlPostDiscountFees := ⟨hlBasePerpTakerFeeMilliBps, hlBasePerpMakerFeeMilliBps⟩

def symmetricPostDiscount : HlPostDiscountFees :=
  ⟨hlPostDiscountSymmetricFeeMilliBps, hlPostDiscountSymmetricFeeMilliBps⟩

private def checkedAdd (x y : UInt64) : Option UInt64 :=
  let n := x.toNat + y.toNat
  if n < 2^64 then some n.toUInt64 else none

def symmetricMilliBps (f : HlPostDiscountFees) : Option UInt64 := do
  return (← checkedAdd f.takerMilliBps f.makerMilliBps) / 2

def symmetricBpsCeiling (f : HlPostDiscountFees) : Option UInt64 := do
  return (← checkedAdd (← f.symmetricMilliBps) (hlFeeMilliBpsPerBps - 1)) / hlFeeMilliBpsPerBps

def symmetricBpsFloor (f : HlPostDiscountFees) : Option UInt64 := do
  return (← f.symmetricMilliBps) / hlFeeMilliBpsPerBps

end HlPostDiscountFees

structure InitMarketConfig where
  maxPortfolioAssets : UInt16
  hMin : UInt64
  hMax : UInt64
  initialPrice : UInt64
  minNonzeroMmReq : Amount
  minNonzeroImReq : Amount
  maintenanceMarginBps : UInt64
  initialMarginBps : UInt64
  maxTradingFeeBps : UInt64
  tradeFeeBaseBps : UInt64
  liquidationFeeBps : UInt64
  liquidationFeeCap : Amount
  minLiquidationAbs : Amount
  maxPriceMoveBpsPerSlot : UInt64
  maxAccrualDtSlots : UInt64
  maxAbsFundingE9PerSlot : UInt64
  minFundingLifetimeSlots : UInt64
  maxAccountBSettlementChunks : UInt64
  maxBankruptCloseChunks : UInt64
  maxBankruptCloseLifetimeSlots : UInt64
  publicBChunkAtoms : Amount
  maintenanceFeePerSlot : Amount
  deriving Repr, BEq

def InitMarketConfig.defaultPermissionless (initialPrice : UInt64) : InitMarketConfig :=
  {
    maxPortfolioAssets := defaultInitMarketSlots
    hMin := defaultHMin
    hMax := defaultHMax
    initialPrice := initialPrice
    minNonzeroMmReq := 599
    minNonzeroImReq := 600
    maintenanceMarginBps := defaultMaintenanceMarginBps
    initialMarginBps := Twap.defaultInitialMarginBps.toUInt64
    maxTradingFeeBps := defaultMaxTradingFeeBps
    tradeFeeBaseBps := hlGeneralTradeFeeBps
    liquidationFeeBps := defaultLiquidationFeeBps
    liquidationFeeCap := maxProtocolFeeAbs
    minLiquidationAbs := 0
    maxPriceMoveBpsPerSlot := defaultMaxPriceMoveBpsPerSlot
    maxAccrualDtSlots := Twap.defaultMaxAccrualDtSlots.toUInt64
    maxAbsFundingE9PerSlot := defaultMaxAbsFundingE9PerSlot
    minFundingLifetimeSlots := defaultMinFundingLifetimeSlots
    maxAccountBSettlementChunks := defaultMaxAccountBSettlementChunks
    maxBankruptCloseChunks := defaultMaxBankruptCloseChunks
    maxBankruptCloseLifetimeSlots := defaultMaxBankruptCloseLifetimeSlots
    publicBChunkAtoms := defaultPublicBChunkAtoms
    maintenanceFeePerSlot := 0 }

private def pushLE (out : ByteArray) (n : Nat) : Nat → ByteArray
  | 0 => out
  | width + 1 => pushLE (out.push n.toUInt8) (n / 256) width

def pushU16 (out : ByteArray) (x : UInt16) := pushLE out x.toNat 2
def pushU64 (out : ByteArray) (x : UInt64) := pushLE out x.toNat 8
def pushU128 (out : ByteArray) (x : Amount) := pushLE out x.val 16

private def opcode (op : UInt8) : ByteArray := ⟨#[op]⟩

def encodeTopUpInsurance (amount : Amount) :=
  pushU128 (opcode ixTopUpInsurance) amount

def encodeInitMarket (c : InitMarketConfig) : ByteArray :=
  let out := opcode ixInitMarket
  let out := pushU16 out c.maxPortfolioAssets
  let out := pushU64 out c.hMin
  let out := pushU64 out c.hMax
  let out := pushU64 out c.initialPrice
  let out := pushU128 out c.minNonzeroMmReq
  let out := pushU128 out c.minNonzeroImReq
  let out := pushU64 out c.maintenanceMarginBps
  let out := pushU64 out c.initialMarginBps
  let out := pushU64 out c.maxTradingFeeBps
  let out := pushU64 out c.tradeFeeBaseBps
  let out := pushU64 out c.liquidationFeeBps
  let out := pushU128 out c.liquidationFeeCap
  let out := pushU128 out c.minLiquidationAbs
  let out := pushU64 out c.maxPriceMoveBpsPerSlot
  let out := pushU64 out c.maxAccrualDtSlots
  let out := pushU64 out c.maxAbsFundingE9PerSlot
  let out := pushU64 out c.minFundingLifetimeSlots
  let out := pushU64 out c.maxAccountBSettlementChunks
  let out := pushU64 out c.maxBankruptCloseChunks
  let out := pushU64 out c.maxBankruptCloseLifetimeSlots
  let out := pushU128 out c.publicBChunkAtoms
  let out := pushU128 out c.maintenanceFeePerSlot
  out

def encodeTopUpBackingBucket (domain : UInt8) (amount : Amount) (expirySlot : UInt64) :=
  pushU64 (pushU128 ((opcode ixTopUpBackingBucket).push domain) amount) expirySlot

def encodeUpdateAuthority (newPubkey : Pubkey) :=
  opcode ixUpdateAuthority ++ ByteArray.mk newPubkey.toArray

def encodeUpdateAssetAuthority (assetIndex : UInt16) (kind : UInt8) (newPubkey : Pubkey) :=
  (pushU16 (opcode ixUpdateAssetAuthority) assetIndex).push kind ++ ByteArray.mk newPubkey.toArray

def encodeUpdateInsurancePolicy (maxBps : UInt16) (depositsOnly : Bool) (cooldownSlots : UInt64) :=
  pushU64 ((pushU16 (opcode ixUpdateInsurancePolicy) maxBps).push
    (if depositsOnly then 1 else 0)) cooldownSlots

def encodeUpdateBackingFeePolicy (domain : UInt8) (feeBps insuranceShareBps : UInt16) :=
  pushU16 (pushU16 ((opcode ixUpdateBackingFeePolicy).push domain) feeBps) insuranceShareBps

def encodeUpdateFeeRedirectPolicy (redirectBps : UInt16) :=
  pushU16 (opcode ixUpdateFeeRedirectPolicy) redirectBps

def encodeUpdateTradeFeePolicy (tradeFeeBaseBps : UInt64) :=
  pushU64 (opcode ixUpdateTradeFeePolicy) tradeFeeBaseBps

def encodeUpdateMarketInitFeePolicy (minInitFee : Amount) :=
  pushU128 (opcode ixUpdateMarketInitFeePolicy) minInitFee

def encodeWithdrawBackingBucket (domain : UInt8) (amount : Amount) :=
  pushU128 ((opcode ixWithdrawBackingBucket).push domain) amount

def encodeWithdrawInsurance (amount : Amount) :=
  pushU128 (opcode ixWithdrawInsurance) amount

def encodeWithdrawInsuranceDomain (domain : UInt8) (amount : Amount) :=
  pushU128 ((opcode ixWithdrawInsuranceDomain).push domain) amount

def encodeSyncBackingDomainLedger (domain : UInt8) :=
  (opcode ixSyncBackingDomainLedger).push domain

def encodeSyncInsuranceLedger := opcode ixSyncInsuranceLedger

structure PercolatorAccounts where
  program : Pubkey
  market : Pubkey
  authority : Pubkey
  authorityToken : Pubkey
  vaultToken : Pubkey
  vaultAuthority : Pubkey
  tokenProgram : Pubkey
  deriving Repr, BEq

structure InitMarketAccounts where
  program : Pubkey
  admin : Pubkey
  market : Pubkey
  collateralMint : Pubkey
  deriving Repr, BEq

structure WithdrawInsuranceAccounts where
  program : Pubkey
  authority : Pubkey
  market : Pubkey
  destinationToken : Pubkey
  vaultToken : Pubkey
  vaultAuthority : Pubkey
  tokenProgram : Pubkey
  deriving Repr, BEq

structure AccountMeta where
  pubkey : Pubkey
  isSigner : Bool
  isWritable : Bool
  deriving Repr, BEq

structure Instruction where
  programId : Pubkey
  accounts : List AccountMeta
  data : ByteArray
  deriving BEq

private def signer (k : Pubkey) : AccountMeta := ⟨k, true, false⟩
private def writable (k : Pubkey) : AccountMeta := ⟨k, false, true⟩
private def readonly (k : Pubkey) : AccountMeta := ⟨k, false, false⟩

def initMarketIx (a : InitMarketAccounts) (c : InitMarketConfig) : Instruction :=
  ⟨a.program, [signer a.admin, writable a.market, readonly a.collateralMint], encodeInitMarket c⟩

private def topUp (a : PercolatorAccounts) (ledger : Option Pubkey) (data : ByteArray) : Instruction :=
  ⟨a.program, [signer a.authority, writable a.market, writable a.authorityToken,
    writable a.vaultToken, readonly a.tokenProgram] ++ ledger.toList.map writable, data⟩

def topUpInsuranceIx (a : PercolatorAccounts) (ledger : Option Pubkey) (amount : Amount) :=
  topUp a ledger (encodeTopUpInsurance amount)

def topUpBackingBucketIx (a : PercolatorAccounts) (ledger : Option Pubkey)
    (domain : UInt8) (amount : Amount) (expirySlot : UInt64) :=
  topUp a ledger (encodeTopUpBackingBucket domain amount expirySlot)

private def withdraw (a : WithdrawInsuranceAccounts) (ledger : Option Pubkey)
    (data : ByteArray) : Instruction :=
  ⟨a.program, [signer a.authority, writable a.market, writable a.destinationToken,
    writable a.vaultToken, readonly a.vaultAuthority, readonly a.tokenProgram] ++
    ledger.toList.map writable, data⟩

def withdrawInsuranceIx (a : WithdrawInsuranceAccounts) (ledger : Option Pubkey) (amount : Amount) :=
  withdraw a ledger (encodeWithdrawInsurance amount)

def withdrawInsuranceDomainIx (a : WithdrawInsuranceAccounts) (ledger : Option Pubkey)
    (domain : UInt8) (amount : Amount) :=
  withdraw a ledger (encodeWithdrawInsuranceDomain domain amount)

def updateAuthorityIx (program currentAuthority newAuthority market : Pubkey) : Instruction :=
  ⟨program, [signer currentAuthority, signer newAuthority, writable market],
    encodeUpdateAuthority newAuthority⟩

def updateAssetAuthorityIx (program currentAuthority newAuthority market : Pubkey)
    (assetIndex : UInt16) (kind : UInt8) : Instruction :=
  ⟨program, [signer currentAuthority, signer newAuthority, writable market],
    encodeUpdateAssetAuthority assetIndex kind newAuthority⟩

private def policy (program authority market : Pubkey) (data : ByteArray) : Instruction :=
  ⟨program, [signer authority, writable market], data⟩

def updateInsurancePolicyIx (program admin market : Pubkey)
    (maxBps : UInt16) (depositsOnly : Bool) (cooldownSlots : UInt64) :=
  policy program admin market (encodeUpdateInsurancePolicy maxBps depositsOnly cooldownSlots)

def updateBackingFeePolicyIx (program insuranceAuthority market : Pubkey)
    (domain : UInt8) (feeBps insuranceShareBps : UInt16) :=
  policy program insuranceAuthority market (encodeUpdateBackingFeePolicy domain feeBps insuranceShareBps)

def updateFeeRedirectPolicyIx (program admin market : Pubkey) (redirectBps : UInt16) :=
  policy program admin market (encodeUpdateFeeRedirectPolicy redirectBps)

def updateTradeFeePolicyIx (program insuranceAuthority market : Pubkey) (tradeFeeBaseBps : UInt64) :=
  policy program insuranceAuthority market (encodeUpdateTradeFeePolicy tradeFeeBaseBps)

def updateMarketInitFeePolicyIx (program admin market : Pubkey) (minInitFee : Amount) :=
  policy program admin market (encodeUpdateMarketInitFeePolicy minInitFee)

def defaultHlTradeFeePolicyIx (program insuranceAuthority market : Pubkey) :=
  updateTradeFeePolicyIx program insuranceAuthority market hlGeneralTradeFeeBps

def hlPostDiscountSymmetricTradeFeePolicyIx (program insuranceAuthority market : Pubkey)
    (fees : HlPostDiscountFees) : Option Instruction := do
  return updateTradeFeePolicyIx program insuranceAuthority market (← fees.symmetricBpsFloor)

def defaultPermissionlessMarketInitFeeIx (program admin market : Pubkey) :=
  updateMarketInitFeePolicyIx program admin market
    ⟨Twap.defaultPermissionlessMarketCreationFeeUsdcAtoms, by decide⟩

def defaultMarket0FeeCaptureIxs (program admin market market0InsuranceAuthority : Pubkey)
    (domainFees : List (UInt8 × UInt16)) : List Instruction :=
  updateFeeRedirectPolicyIx program admin market market0FeeShareBps ::
    domainFees.map fun (domain, fee) =>
      updateBackingFeePolicyIx program market0InsuranceAuthority market domain fee market0FeeShareBps

private theorem pushLE_size (out : ByteArray) (n width : Nat) :
    (pushLE out n width).size = out.size + width := by
  induction width generalizing out n with
  | zero => rfl
  | succ w ih => rw [pushLE, ih, ByteArray.size_push]; omega

theorem init_size (c : InitMarketConfig) : (encodeInitMarket c).size = 219 := by
  simp only [encodeInitMarket, pushU16, pushU64, pushU128, pushLE_size]
  rfl

theorem fee_capture_count (p a m i : Pubkey) (fees : List (UInt8 × UInt16)) :
    (defaultMarket0FeeCaptureIxs p a m i fees).length = fees.length + 1 := by
  simp [defaultMarket0FeeCaptureIxs]

theorem rotate_signatures (p old next m : Pubkey) (asset : UInt16) (kind : UInt8) :
    (updateAssetAuthorityIx p old next m asset kind).accounts.filter (·.isSigner) =
      [⟨old, true, false⟩, ⟨next, true, false⟩] := by
  rfl

end DecisionGov.V16
