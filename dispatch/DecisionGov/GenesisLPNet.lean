import DecisionGov.GenesisLPCommon

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

namespace DecisionGov.GenesisLP
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

private abbrev bad := Err.invalidAccountData

/- No gross-fee, pool or insurance withdrawal instruction. The accounting
   program signs for a market-specific net settlement and supplies the quote
   in this same instruction. An unsolicited token transfer earns no credit. -/
namespace Net
accounts Credit := book, cfg, accounting, authority, source, mint, lp, dest, tok
open Credit

def settlement : PdaCheck (Fin count) where
  tag := 0x3174656e -- net1
  seed1 := .account cfg
  seed2 := .key (.field cfg 352)
  prog := .account accounting
  account := authority

structure Income where
  phase : UInt64
  goal : UInt64
  committed : UInt64
  pending : UInt64
  amount : UInt64
  decimals : UInt8

structure Split where
  committed : UInt64
  pending : UInt64

/-- Only an uncovered part of the initial target can take net revenue.
    Further receipts cannot restart bootstrap after a withdrawal. -/
@[inline, dsl_unroll] def splitNet (v : Income) (_ : UInt64) : Scalar Split := do
  Scalar.require ((v.phase == 1 || v.phase == 2) && v.amount > 0) bad
  let gap ← Scalar.sub v.goal v.committed
  let contribution := if v.phase == 2 then 0 else if v.amount < gap then v.amount else gap
  let funded ← Scalar.add v.committed contribution
  let extra ← Scalar.sub v.amount contribution
  let pending ← Scalar.add v.pending extra
  return ⟨funded, pending⟩

def collect : BoundCpiSpecExt (Fin count) Income Split :=
  .unsigned (.const tokenId) tok 328 16
    (fun v _ _ => .u8 12 <| .u64 v.amount <| .u8 v.decimals .nil)
    (fun _ _ _ => .cons source true false <| .cons mint false false <|
      .cons dest true false <| .cons authority false true .nil)

/-- No LP signature is passed to the transfer. The source PDA must already
    be a signer provided by the settlement program. -/
@[inline] def credit (_ : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 9 Income Split where
  targets := fun _ => book
  specs := [(book, bookSpec true), (authority, { signer := true }),
    (cfg, { minSize := 384, exactSize := some 384, magic := some (0, 0x31474643) }),
    (source, tokenSpec tok), (dest, tokenSpec tok),
    (mint, { owner := .account tok, minSize := 82, exactSize := some 82 })]
  distinct := [(source, dest)]
  read := do
    Query.check ((← ixLen) == 9) Err.invalidInstructionData
    requireKeyEqConst (.owner cfg) escrowId
    Query.check (← same (.field book 8) (.account cfg)) bad
    Query.check (← same (.field book 104) (.account accounting)) bad
    Query.check (← same (.field book 168) (.account mint)) bad
    Query.check (← same (.field source 32) (.account authority)) bad
    Query.check (← same (.field source 0) (.account mint)) bad
    requireTreasury dest mint lp tok
    return ⟨← word book 200, ← word book 216, ← word book 224, ← word book 232,
      ← arg 1, ← byte mint 44⟩
  compute := splitNet
  fields := fun _ _ _ out =>
    Writes.put 224 out.committed <| Writes.put 232 out.pending Writes.nil
  event := fun v slot out => ⟨2, slot, v.amount, out.committed, out.pending⟩
  after := fun v slot out p => do
    let _ ← settlement.run p
    requireAta (p.slot lp) (p.slot tok) (p.slot mint) (p.slot dest)
    collect.toAfter v slot out p

def creditNet (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda (lpCheck book lp) credit (input := input))

end Net
end DecisionGov.GenesisLP
