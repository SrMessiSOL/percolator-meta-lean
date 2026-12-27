import DecisionGov.AccountWire

/-! Match the original Rust accounting readers on their identical input bytes.
    Layout constants are test parameters, independently specified here for
    percolator 143e68c4 and percolator-prog da64be63. -/
set_option autoImplicit false
open DecisionGov DecisionGov.AccountWire

private def slots : Slots := ⟨726,1797,34,281⟩
private def scale := 10^12
private def backing : Accounting.Domains BackingOffsets := ⟨⟨955,1019⟩,⟨1052,1116⟩⟩
private def insurance : InsuranceOffsets :=
  ⟨301,285,445,⟨⟨499,531,1141⟩,⟨515,547,1213⟩⟩,scale⟩
private def sides : Accounting.Domains SideOffsets :=
  ⟨⟨273,209,241,353,385,417,449,305,321,497,563⟩,
   ⟨289,225,257,369,401,433,465,313,329,498,571⟩⟩

private def fmt {α : Type} [ToString α] : Read α → String
  | .ok value => toString value
  | .error .invalidHeader => "InvalidHeader"
  | .error .invalidAsset => "InvalidAsset"
  | .error .invalidAccounting => "InvalidAccounting"
  | .error .truncated => "Truncated"

private def key (x : Nat) := s!"{x % 2^128}:{x / 2^128}"
private def pair (x : Nat × Nat) := s!"{x.1},{x.2}"

private def snapshot (p : PortfolioRewardSnapshot) : String :=
  let c := p.counters
  String.intercalate "," [key p.marketGroup, key p.portfolio, key p.owner, toString p.portfolioId,
    toString c.crystallized, toString c.spent, toString c.received,
    toString c.fundingPaid.long, toString c.fundingReceived.long,
    toString c.fundingPaid.short, toString c.fundingReceived.short,
    toString (Accounting.hasRewardTelemetry c)]

private def amounts (v : Accounting.InsuranceAssetBalance) : String :=
  let l := v.domains.long
  let r := v.domains.short
  s!"{l.remaining},{l.withdrawable},{r.remaining},{r.withdrawable},{v.remaining},{v.withdrawable}"

private def balances (v : Accounting.Domains Accounting.BackingDomainBalance) : String :=
  s!"{v.long.principal},{v.long.earnings},{v.short.principal},{v.short.earnings}"

private def fields (kind arg : Nat) (d : ByteArray) : List String :=
  match kind with
  | 0 => [
      fmt ((bytes d arg 32).map fun b => key ((MetaWire.word b 0 32).getD 0)),
      fmt (readU16 d arg), fmt (readU32 d arg), fmt (readU64 d arg), fmt (readU128 d arg)]
  | 1 => [
      fmt ((validateHeader d 1).map fun _ => true),
      fmt ((validateMarket d).map fun _ => true),
      fmt ((readMarketAuthority d).map key),
      fmt (readMaintenanceFeePerSlot d), fmt (readPermissionlessMarketInitFee d),
      fmt (readTradeFeeBaseBps d), fmt ((readPermissionlessResolvePolicy d).map pair),
      fmt (permissionlessResolutionMatured d 581 arg.toUInt64),
      fmt (allSecondaryAssetsRetired d slots), fmt (marketIsResolvedAndEmpty d 594 317 485),
      fmt (marketIsLive d 594), fmt ((marketSlotCounts d slots).map pair)]
  | 2 => [
      fmt ((validateAsset d slots arg).map fun _ => true),
      fmt (assetWrapperOffset slots arg), fmt (assetEngineOffset slots arg),
      fmt (readAssetMarketId d slots arg 0),
      fmt ((readAssetBackingAuthority d slots arg).map key),
      fmt ((readAssetInsuranceAuthority d slots arg).map key),
      fmt ((readAssetInsuranceOperator d slots arg).map key),
      fmt ((readAssetAdmin d slots arg).map key),
      fmt (assetHasPositionOrLossState d slots arg sides),
      fmt ((readAssetBackingBalances d slots arg scale backing).map balances),
      fmt ((readAssetInsuranceBalance d slots arg insurance).map amounts),
      fmt (readAssetInsuranceRemaining d slots arg insurance)]
  | 3 =>
    let account := arg * ((2^256 - 1) / 255)
    [fmt ((readPortfolioRewardSnapshot d account 9411).map snapshot),
     fmt ((readPortfolioRewardSnapshotForCleanup d account 9411).map snapshot),
     fmt ((readPortfolioRewardSnapshotInner d account 9411 false).map snapshot),
     fmt ((readPortfolioRewardSnapshotInner d account 9411 true).map snapshot)]
  | _ => []

def main : IO Unit := do
  let raw ← IO.FS.readBinFile "build/differential/accounting.bin"
  let mut pos := 0
  while pos < raw.size do
    let some kind := raw[pos]? | throw (IO.userError "missing kind")
    let some arg := MetaWire.word raw (pos+1) 8 | throw (IO.userError "missing argument")
    let some n := MetaWire.word raw (pos+9) 4 | throw (IO.userError "missing size")
    pos := pos + 13
    if kind > 3 || pos+n > raw.size then throw (IO.userError "invalid accounting case")
    let data := raw.extract pos (pos+n)
    let result := String.intercalate " " (fields kind.toNat arg data)
    IO.println s!"{kind} {arg} {n} {result}"
    pos := pos+n
