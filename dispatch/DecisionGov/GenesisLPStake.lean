import DecisionGov.GenesisLPCommon

/-!
COIN support for a successor market. Each campaign has its own escrow ATA.
Both records are 80 bytes. CMP1 stores book @8, proposal @40, total @72.
RCP1 stores campaign @8, supporter @40, amount @72. Only its eight-byte
header changes on refund (RCP2). The LP never spends the pledged COIN.
-/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

namespace DecisionGov.GenesisLP.Stake
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

private abbrev bad := Err.invalidAccountData
abbrev campaignMagic : UInt64 := 0x31504d43 -- CMP1
private abbrev receiptMagic : UInt64 := 0x31504352 -- RCP1
private abbrev refunded : UInt64 := 0x32504352 -- RCP2

@[inline, dsl_unroll] def recordSpec {ι : Type} (magic : UInt64) (fresh : Bool) : AccountSpec ι :=
  { owner := .program, writable := true, signer := fresh, minSize := 80,
    exactSize := some 80, magic := some (0, magic) }

@[inline, dsl_unroll] def stakeCheck {ι : Type} (campaign authority : ι) : PdaCheck ι where
  tag := 0x316b7473 -- stk1
  seed1 := .account campaign
  account := authority

structure CampaignInfo where
  ledger : Pubkey
  vote : Pubkey
  number : UInt64
  endSlot : UInt64

/- Op 8 [8]. Accounts book, realm, proposal, campaign (fresh signer, writable). -/
accounts Start := book, realm, proposal, campaign

open Start in
@[inline] def start (_ : UInt64) : Handler 1 (Fin Start.count) 1 CampaignInfo Unit where
  targets := fun _ => campaign
  specs := [(book, bookSpec false), (campaign, recordSpec 0 true),
    (realm, { minSize := 160, exactSize := some 160, tag := some (0, 0x4c525446) }),
    (proposal, { minSize := 144, exactSize := some 144, tag := some (0, 0x50525647) })]
  read := do
    Query.check ((← ixLen) == 1 && (← argByteAt 0) == 8) Err.invalidInstructionData
    requireKeyEqConst (.owner realm) govId
    requireKeyEqConst (.owner proposal) govId
    requireLamports realm
    requireLamports proposal
    Query.check ((← word book 200) == 2) bad
    Query.check (← same (.field book 40) (.account realm)) bad
    Query.check (← same (.field proposal 8) (.account realm)) bad
    Query.check ((← byte proposal 4) == 0) bad
    let number ← word proposal 40
    Query.check ((← word book 240) <= number && number < (← word realm 152)) bad
    return ⟨← readKey book, ← readKey proposal, number, ← word proposal 120⟩
  compute := fun v slot => Scalar.require (slot < v.endSlot) bad
  fields := fun _ v _ _ =>
    Writes.put 0 campaignMagic <| putPubkey 8 v.ledger <| putPubkey 40 v.vote <|
    Writes.put 72 0 Writes.nil
  event := fun v slot _ => ⟨8, slot, v.number, v.endSlot, 0⟩

/-- Compile SPL account validation separately from the receipt writes. -/
@[inline] def slots (a b c d : AccountView) (i : Fin 4) : AccountView :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def escrow : Query (Fin 4) 0 Unit := do
  checkSpecs [(0, tokenSpec 3)]
  requireTreasury 0 1 2 3

@[noinline] def checkEscrow (vault mint authority token : AccountView) : SolanaM Unit := do
  let p := Query.Cursor.fixed (slots vault mint authority token) ⟨0, 0⟩ 0
  unroll_handler [slots, escrow] (escrow.run p)
  requireAta authority token mint vault

def personal : Query (Fin 4) 0 Unit := do
  checkSpecs [(0, tokenSpec 3)]
  Query.check (← same (.field 0 0) (.account 1)) bad
  Query.check (← same (.field 0 32) (.account 2)) bad
  Query.check ((← byte 0 108) == 1) bad

@[noinline] def checkWallet (wallet mint supporter token : AccountView) : SolanaM Unit :=
  let p := Query.Cursor.fixed (slots wallet mint supporter token) ⟨0, 0⟩ 0
  unroll_handler [slots, personal] (personal.run p)

@[inline, dsl_unroll] def coinTransfer {ι α : Type} (token src mint dst auth : ι)
    (qty : α → UInt64) (decimals : α → UInt8) : BoundCpiSpecExt ι α UInt64 :=
  .unsigned (.const tokenId) token 328 16
    (fun v _ _ => .u8 12 <| .u64 (qty v) <| .u8 (decimals v) .nil)
    (fun _ _ _ => .cons src true false <| .cons mint false false <|
      .cons dst true false <| .cons auth false true .nil)

structure Support where
  pool : Pubkey
  owner : Pubkey
  amount : UInt64
  total : UInt64
  decimals : UInt8

/- Op 9 [9, amount:u64]. Accounts book, campaign (w), receipt (fresh signer, w),
   supporter (signer), mint, wallet (w), authority, vault (w), token. -/
accounts Deposit := book, campaign, receipt, supporter, mint, wallet, authority, vault, token

open Deposit in
@[inline] def deposit (_ : PdaSigner (Fin Deposit.count)) (_ : UInt64) :
    Handler 2 (Fin Deposit.count) 9 Support UInt64 where
  targets := fun i => if i = 0 then campaign else receipt
  distinct := [(campaign, receipt), (wallet, vault)]
  errAlias := bad
  specs := [(book, bookSpec false), (campaign, recordSpec campaignMagic false),
    (receipt, recordSpec 0 true), (supporter, { signer := true }),
    (mint, { owner := .account token, minSize := 82, exactSize := some 82 })]
  read := do
    Query.check ((← ixLen) == 9 && (← argByteAt 0) == 9) Err.invalidInstructionData
    Query.check ((← word book 200) == 2) bad
    Query.check (← same (.field campaign 8) (.account book)) bad
    Query.check (!(← same (.field book 304) (.account campaign))) bad
    Query.check (← same (.field book 136) (.account mint)) bad
    return ⟨← readKey campaign, ← readKey supporter, ← arg 1, ← word campaign 72, ← byte mint 44⟩
  compute := fun v _ => do
    Scalar.require (v.amount > 0) bad
    Scalar.add v.total v.amount
  fields := fun i v _ total =>
    if i = 0 then Writes.put 72 total Writes.nil
    else Writes.put 0 receiptMagic <| putPubkey 8 v.pool <| putPubkey 40 v.owner <|
      Writes.put 72 v.amount Writes.nil
  event := fun v slot total => ⟨9, slot, v.amount, total, 0⟩
  after := fun v slot total p => do
    checkWallet (p.slot wallet) (p.slot mint) (p.slot supporter) (p.slot token)
    checkEscrow (p.slot vault) (p.slot mint) (p.slot authority) (p.slot token)
    (coinTransfer token wallet mint vault supporter Support.amount Support.decimals).toAfter v slot total p

structure Refund where
  amount : UInt64
  total : UInt64
  decimals : UInt8
  active : Bool

/- Op 10 [10]. Same accounts as op 9, receipt writable but not a signer,
   followed by market and lp. An inactive campaign needs no live market. -/
accounts Exit := book, campaign, receipt, supporter, mint, wallet, authority, vault, token, market, lp

open Exit in
def decision : PdaCheck (Fin Exit.count) where
  tag := 0x6d747566 -- futm
  seed1 := .key (.field book 40)
  seed2 := .key (.field campaign 40)
  prog := .owner market
  account := market

open Exit in
@[inline, dsl_unroll] def resolved : Query (Fin Exit.count) 1 Unit := do
  checkSpecs [(market, { minSize := 200, exactSize := some 200, tag := some (0, 0x4d545546) })]
  requireKeyEqConst (.owner market) govId
  requireLamports market
  Query.check (← same (.field campaign 40) (.field book 248)) bad
  Query.check (← same (.field market 8) (.field book 40)) bad
  Query.check (← same (.field market 40) (.field campaign 40)) bad
  Query.check (← same (.field market 72) (.account lp)) bad
  let outcome ← byte market 4
  Query.check (outcome == 1 || outcome == 2) bad

open Exit in
@[inline] def refund (signer : PdaSigner (Fin Exit.count)) (_ : UInt64) :
    Handler 2 (Fin Exit.count) 1 Refund UInt64 where
  targets := fun i => if i = 0 then campaign else receipt
  distinct := [(campaign, receipt), (wallet, vault)]
  errAlias := bad
  specs := [(book, bookSpec false), (campaign, recordSpec campaignMagic false),
    (receipt, recordSpec receiptMagic false), (supporter, { signer := true }),
    (mint, { owner := .account token, minSize := 82, exactSize := some 82 })]
  read := do
    Query.check ((← ixLen) == 1 && (← argByteAt 0) == 10) Err.invalidInstructionData
    Query.check (← same (.field campaign 8) (.account book)) bad
    Query.check (← same (.field receipt 8) (.account campaign)) bad
    Query.check (← same (.field receipt 40) (.account supporter)) bad
    Query.check (← same (.field book 136) (.account mint)) bad
    let active ← same (.field book 304) (.account campaign)
    Query.branch active resolved (Pure.pure ())
    return ⟨← word receipt 72, ← word campaign 72, ← byte mint 44, active⟩
  compute := fun v _ => Scalar.sub v.total v.amount
  fields := fun i _ _ total =>
    if i = 0 then Writes.put 72 total Writes.nil else Writes.put 0 refunded Writes.nil
  event := fun v slot total => ⟨10, slot, v.amount, total, 0⟩
  after := fun v slot total p => do
    if v.active then
      let _ ← (lpCheck book lp).run p
      let _ ← decision.run p
      Pure.pure ()
    checkWallet (p.slot wallet) (p.slot mint) (p.slot supporter) (p.slot token)
    checkEscrow (p.slot vault) (p.slot mint) (p.slot authority) (p.slot token)
    (coinTransfer token vault mint wallet authority Refund.amount Refund.decimals).toAfterSigned signer v slot total p

def openCampaign (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Start.count
    (fun i => Handler.entry start getClockSlot Err.invalidAccountData i)
    Err.invalidArgument input)

def pledge (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Deposit.count
    (fun i => Handler.entryPda (stakeCheck Deposit.campaign Deposit.authority) deposit
      Err.invalidAccountData (input := i)) Err.invalidArgument input)

def release (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Exit.count
    (fun i => Handler.entryPda (stakeCheck Exit.campaign Exit.authority) refund
      Err.invalidAccountData (input := i)) Err.invalidArgument input)

end DecisionGov.GenesisLP.Stake
