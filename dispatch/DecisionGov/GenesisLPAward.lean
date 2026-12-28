import DecisionGov.GenesisLPCommon

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

namespace DecisionGov.GenesisLP
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

private abbrev bad := Err.invalidAccountData

/- Before the vote the participants can inspect the book, whose key derives
   their LP. The nominated recipient in the winning plan must be this PDA. -/
namespace Register
accounts Init := book, cfg, realm, first, accounting, lp
open Init

structure Binding where
  genesis : Pubkey
  dao : Pubkey
  proposal : Pubkey
  source : Pubkey
  coin : Pubkey
  quote : Pubkey
  thresholdBps : UInt64

@[inline] def init (_ : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 9 Binding Unit where
  targets := fun _ => book
  specs := [(book, { owner := .program, writable := true, signer := true, minSize := bookSize,
                     exactSize := some bookSize, magic := some (0, 0) }),
            (cfg, { minSize := 384, exactSize := some 384, magic := some (0, 0x31474643) }),
            (realm, { minSize := 160, exactSize := some 160, tag := some (0, 0x4c525446) })]
  read := do
    Query.check ((← ixLen) == 9) Err.invalidInstructionData
    requireKeyEqConst (.owner cfg) escrowId
    requireKeyEqConst (.owner realm) govId
    Query.check ((← word cfg 8) == 0) bad
    Query.check (← same (.field cfg 16) (.field realm 8)) bad
    Query.check (← same (.field cfg 80) (.field realm 40)) bad
    Query.check (!(← same (.field cfg 16) (.field cfg 80))) bad
    return ⟨← readKey cfg, ← readKey realm, ← readKey first, ← readKey accounting,
      ← pubkeyField cfg 16, ← pubkeyField cfg 80, ← arg 1⟩
  compute := fun d _ => Scalar.require (d.thresholdBps > 0 && d.thresholdBps <= 10000) bad
  fields := fun _ d _ _ =>
    Writes.put 0 0x31504c47 <| putPubkey 8 d.genesis <| putPubkey 40 d.dao <|
    putPubkey 72 d.proposal <| putPubkey 104 d.source <| putPubkey 136 d.coin <|
    putPubkey 168 d.quote <| Writes.put 200 0 <| Writes.put 208 0 <| Writes.put 216 0 <|
    Writes.put 224 0 <| Writes.put 232 0 <| Writes.put 240 0 <|
    putPubkey 248 d.proposal <| Writes.put 280 0 <| Writes.put 288 0 <|
    Writes.put 296 d.thresholdBps <| putPubkey 304 ⟨0, 0, 0, 0⟩ Writes.nil
  event := fun d slot _ => ⟨0, slot, d.thresholdBps, 0, 0⟩
  after := fun _ _ _ p => do
    SolanaM.require (← AccountView.isExecutable (p.slot accounting)) Err.incorrectProgramId

def bindBook (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda (lpCheck book lp) init (input := input))

end Register

namespace Award
accounts Claim := book, cfg, plan, lp, coin, vault, auth, dest, tok, escrow
open Claim

structure AwardData where
  index : UInt64
  coins : UInt64
  target : UInt64

def claimCpi : BoundCpiSpecExt (Fin count) AwardData Unit :=
  .unsigned (.const escrowId) escrow 616 16
    (fun v _ _ => IxBytes.u8 9 (IxBytes.u64 v.index IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons cfg true false <| .cons plan true false <|
      .cons lp false true <| .cons coin false false <| .cons vault true false <|
      .cons auth false false <| .cons tok false false <| .cons dest true false .nil)

/-- Escrow authenticates the winner, position index, deadline and claim bit.
    A refused transfer also rolls back the phase change and both quantities. -/
@[inline] def claim (signer : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 1 AwardData Unit where
  targets := fun _ => book
  specs := [(book, bookSpec true),
    (cfg, { owner := .account escrow, writable := true, minSize := 384,
            exactSize := some 384, magic := some (0, 0x31474643) }),
    (plan, { owner := .account escrow, writable := true, minSize := 176,
             magic := some (0, 0x314e4c50) }), (dest, tokenSpec tok), (vault, { writable := true })]
  read := do
    Query.check ((← ixLen) == 1) Err.invalidInstructionData
    Query.check ((← word book 200) == 0 && (← word plan 104) == 2) bad
    Query.check (← same (.field book 8) (.account cfg)) bad
    Query.check (← same (.field cfg 200) (.account plan)) bad
    Query.check (← same (.field plan 8) (.account cfg)) bad
    Query.check (← same (.field plan 112) (.account lp)) bad
    Query.check (← same (.field book 136) (.account coin)) bad
    requireTreasury dest coin lp tok
    return ⟨← word plan 144, ← word plan 152, ← word plan 160⟩
  compute := fun d _ => Scalar.require (d.coins > 0 && d.target > 0) bad
  fields := fun _ d _ _ =>
    Writes.put 200 1 <| Writes.put 208 d.coins <| Writes.put 216 d.target Writes.nil
  event := fun d slot _ => ⟨1, slot, d.index, d.coins, d.target⟩
  after := fun d slot u p => do
    requireAta (p.slot lp) (p.slot tok) (p.slot coin) (p.slot dest)
    claimCpi.toAfterSigned signer d slot u p

def claimAward (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda (lpCheck book lp) claim (input := input))

end Award
end DecisionGov.GenesisLP
