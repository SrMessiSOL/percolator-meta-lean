import DecisionGov.GenesisLPCommon
import DecisionGov.GenesisLPSettlement

/-!
A separate accounting adapter for Genesis markets using Percolator Core.
The configured reward recipient signs the net amount after accounting for
market obligations and insurance. Core does not publish a net-surplus field.
Only Core op 21 can fund the transfer. Neither a pre-existing token balance
nor a caller's assertion in isolation is a settlement.
-/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

namespace DecisionGov.GenesisLPCore
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt DecisionGov.GenesisLP DecisionGov.GenesisLPSettlement

private abbrev bad := Err.invalidAccountData

accounts Settle := book, cfg, accounting, authority, source, mint, lp, dest, token, custody,
  pool, dex, market, collector, vault, core
open Settle

def accountsForNet : Accounts (Fin count) :=
  ⟨book, cfg, accounting, authority, source, mint, lp, dest, token, custody, market⟩

structure Receipt where
  net : UInt64
  accrued : UInt64
  transit : UInt64
  treasury : UInt64

/-- Claim exactly the signed amount. Core interprets zero as a full sweep,
    so the handler rejects it before making this call. -/
def claim : BoundCpiSpecExt (Fin count) Receipt Unit :=
  .unsigned (.field cfg 288) core 544 16
    (fun v _ _ => .u8 21 <| .u64 v.net .nil)
    (fun _ _ _ => .cons dex false false <| .cons market true false <|
      .cons collector false true <| .cons source true false <|
      .cons mint false false <| .cons vault true false <| .cons token false false .nil)

open LeanSVM.AccountView in
@[noinline] def increase (wallet : AccountView) (before net : UInt64) : SolanaM Unit := do
  SolanaM.require ((← dataLen wallet) == 165) bad
  let post ← readDataU64 wallet 64
  SolanaM.require (post >= before && post - before == net) bad

/-- Check the economic identity of the insured market. Keep this read-only
    query separate from the two cross-program calls. -/
@[inline] def venueSlots (config insurance engine venue position : AccountView) (i : Fin 5) : AccountView :=
  match i.val with
  | 0 => config
  | 1 => insurance
  | 2 => engine
  | 3 => venue
  | _ => position

def venueCheck : Query (Fin 5) 0 Unit := do
  checkSpecs [(1, { minSize := 168, exactSize := some 168, tag := some (0, 0x50534e49) }),
    (3, { owner := .account 2, minSize := 80, exactSize := some 80, tag := some (0, 0x58454450) })]
  Query.check (← same (.field 0 256) (.owner 1)) bad
  Query.check (← same (.field 0 288) (.account 2)) bad
  Query.check (← same (.field 0 320) (.account 1)) bad
  Query.check (← same (.field 0 352) (.account 4)) bad
  requireLamports 1
  Query.check ((← byte 1 5) == 0) bad
  Query.check (← same (.field 1 24) (.account 2)) bad
  Query.check (← same (.field 1 56) (.account 3)) bad
  Query.check (← same (.field 1 88) (.account 4)) bad
  Query.check (← same (.field 1 120) (.field 0 80)) bad
  Query.check ((← word 1 160) == (← word 4 8)) bad
  Query.check (← same (.field 3 8) (.field 0 80)) bad
  Query.check (← same (.field 4 16) (.account 3)) bad
  Query.check (← same (.field 4 112) (.account 1)) bad

@[noinline] def venue (config insurance engine venueKey position : AccountView) : SolanaM Unit :=
  let p := Query.Cursor.fixed (venueSlots config insurance engine venueKey position) ⟨0, 0⟩ 0
  unroll_handler [venueSlots, venueCheck] (venueCheck.run p)

/-- Match the signed insured Genesis, the active insurance pool and the
    market generation. The custody callee independently checks the elected
    book, LP PDA, canonical beneficiary ATA and net1 signature. -/
@[inline] def settle (signer : PdaSigner (Fin count)) (_ : UInt64) : Handler 0 (Fin count) 9 Receipt Unit where
  targets := Fin.elim0
  specs := [
    (cfg, { minSize := 384, exactSize := some 384, magic := some (0, 0x31474643) }),
    (book, { owner := .account custody, minSize := 248, magic := some (0, 0x31504c47) }),
    (dex, { minSize := 80 }),
    (market, { owner := .account core, minSize := 456, exactSize := some 456, tag := some (0, 0x50544b4d) }),
    (collector, { signer := true }),
    (source, { owner := .account token, minSize := 165, exactSize := some 165 }),
    (dest, { owner := .account token, minSize := 165, exactSize := some 165 })]
  read := do
    Query.check ((← ixLen) == 9 && (← argByteAt 0) == 0) Err.invalidInstructionData
    requireKeyEqConst (.owner cfg) escrowId
    requireKeyEqConst (.owner book) custodyId
    Query.check (← same (.account accounting) .program) bad
    Query.check (← same (.field book 104) .program) bad
    Query.check (← same (.field book 8) (.account cfg)) bad
    Query.check (← same (.field book 168) (.account mint)) bad
    -- A completed sweep changes cfg phase 1 to 2. The winning book remains live.
    let phase ← word book 200
    Query.check (phase == 1 || phase == 2) bad
    Query.check (← same (.field cfg 80) (.account mint)) bad
    Query.check (← same (.field dex 40) (.account vault)) bad
    Query.check (← same (.field market 80) (.account collector)) bad
    requireTreasury source mint authority token
    return ⟨← arg 1, ← word market 400, ← word source 64, ← word dest 64⟩
  compute := fun v _ => Scalar.require (v.net > 0 && v.net <= v.accrued) bad
  fields := fun i => Fin.elim0 i
  event := fun v slot _ => ⟨0, slot, v.net, v.accrued, v.accrued - v.net⟩
  after := fun v slot u p => do
    venue (p.slot cfg) (p.slot pool) (p.slot core) (p.slot dex) (p.slot market)
    requireAta (p.slot authority) (p.slot token) (p.slot mint) (p.slot source)
    claim.toAfter v slot u p
    increase (p.slot source) v.transit v.net
    SolanaM.require ((← AccountView.readDataU64 (p.slot market) 400) == v.accrued - v.net) bad
    (payment accountsForNet).toAfterSigned signer v.net slot u p
    SolanaM.require ((← AccountView.readDataU64 (p.slot source) 64) == v.transit) bad
    increase (p.slot dest) v.treasury v.net

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entryPda (signerFor accountsForNet) settle Err.invalidAccountData (input := i))
    Err.invalidArgument input)

end DecisionGov.GenesisLPCore
