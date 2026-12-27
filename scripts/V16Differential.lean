import DecisionGov.V16

/- Compare program id, ordered keys, signer/writable bits and instruction bytes
   before Solana transaction compilation. The Rust fixture uses the same keys. -/
open DecisionGov.V16

private def k (i : UInt8) : Pubkey := Vector.replicate 32 i

private def emit (data : ByteArray) : IO Unit :=
  IO.println (String.intercalate "," (data.data.toList.map toString))

private def instruction (ix : Instruction) : IO Unit := do
  let mut data := ByteArray.mk ix.programId.toArray
  for a in ix.accounts do
    data := data ++ ByteArray.mk a.pubkey.toArray
    data := data.push (if a.isSigner then 1 else 0)
    data := data.push (if a.isWritable then 1 else 0)
  emit (data ++ ix.data)

private def showFee (x : Option UInt64) := (x.map toString).getD "-"

def main : IO Unit := do
  let p := k 1
  let a := k 2
  let m := k 3
  let next := k 10
  let top : PercolatorAccounts := ⟨p, m, a, k 5, k 6, k 7, k 8⟩
  let withdraw : WithdrawInsuranceAccounts := ⟨p, a, m, k 5, k 6, k 7, k 8⟩
  for n in ([0, 1, 255, 256, 9999, 0x123456789abcdef, 2^64, 2^127+3, 2^128-1] : List Nat) do
    let some amount := amountOfNat n | throw (IO.userError "invalid fixture amount")
    let x := n.toUInt64
    let b := n.toUInt16
    let d := n.toUInt8
    emit (pushU128 (pushU64 (pushU16 ⟨#[71]⟩ b) x) amount)
    emit (encodeWithdrawBackingBucket d amount)
    emit (encodeSyncBackingDomainLedger d)
    emit encodeSyncInsuranceLedger
    instruction (initMarketIx ⟨p, a, m, k 4⟩ (.defaultPermissionless x))
    for ledger in [none, some (k 9)] do
      instruction (topUpInsuranceIx top ledger amount)
      instruction (topUpBackingBucketIx top ledger d amount x)
      instruction (withdrawInsuranceIx withdraw ledger amount)
      instruction (withdrawInsuranceDomainIx withdraw ledger d amount)
    instruction (updateAuthorityIx p a next m)
    instruction (updateAssetAuthorityIx p a next m b d)
    instruction (updateInsurancePolicyIx p a m b (d % 2 == 1) x)
    instruction (updateBackingFeePolicyIx p a m d b 2000)
    instruction (updateFeeRedirectPolicyIx p a m b)
    instruction (updateTradeFeePolicyIx p a m x)
    instruction (updateMarketInitFeePolicyIx p a m amount)
    instruction (defaultHlTradeFeePolicyIx p a m)
    instruction (defaultPermissionlessMarketInitFeeIx p a m)
    for ix in defaultMarket0FeeCaptureIxs p a m next [(d,b), (1,300)] do
      instruction ix
    for f in [HlPostDiscountFees.basePerps, .symmetricPostDiscount, ⟨x,1001⟩] do
      IO.println (String.intercalate "," [toString f.takerMilliBps, toString f.makerMilliBps,
        showFee f.symmetricMilliBps, showFee f.symmetricBpsCeiling, showFee f.symmetricBpsFloor])
      match hlPostDiscountSymmetricTradeFeePolicyIx p a m f with
      | some ix => instruction ix
      | none => IO.println "-"
