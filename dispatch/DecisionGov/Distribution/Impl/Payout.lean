import DecisionGov.Distribution.Impl.Common
import LeanSVM.Verify.DslPubkeyQuery

/-! Distribution 4 and 5. The selected entry determines the claim amount
    and the Handler's only write. Burn reads the actual SPL vault balance. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace DecisionGov.Distribution
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslMultiWrite
open LeanSVM.AccountView

private abbrev invalid := Err.invalidAccountData
private abbrev badIx := Err.invalidInstructionData
private abbrev tokenKey : Pubkey :=
  ⟨CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3⟩

@[inline] def payoutDeadline (sealSlot window : UInt64) : UInt64 :=
  let stop := sealSlot + window
  if stop < sealSlot then 0xffffffffffffffff else stop

structure PayoutData where
  sealSlot : UInt64
  window : UInt64
  amount : UInt64

@[inline, dsl_unroll] def claimAmount (index entries : UInt32) (v : PayoutData)
    (slot : UInt64) : Scalar UInt64 := do
  Scalar.require (slot < payoutDeadline v.sealSlot v.window) badIx
  Scalar.require (index < entries && v.amount != 0) badIx
  return v.amount

@[inline, dsl_unroll] def burnAmount (v : PayoutData) (slot : UInt64) : Scalar UInt64 := do
  Scalar.require (slot >= payoutDeadline v.sealSlot v.window) badIx
  return v.amount

-- SPL Token unpack accepts only initialized or frozen accounts and valid
-- COption tags. Claim additionally requires an unfrozen destination.
@[inline, dsl_unroll] def checkPayoutAccount {ι : Type} {l : Nat}
    (cfg vault account token : ι) (destination : Bool) : Query ι l Unit := do
  requireKeyEqConst (.account token) tokenKey Err.incorrectProgramId
  requirePubkeyFieldNonZero cfg 120
  Query.check (← same (.account vault) (.field cfg 40)) invalid
  Query.check (← same (.owner account) (.account token)) Err.illegalOwner
  Query.check (← same (.field account 0) (.field cfg 8)) invalid
  let state ← byte account 108
  Query.check (state == 1 || (!destination && state == 2)) invalid
  Query.check ((← tag account 72) <= 1 && (← tag account 109) <= 1 && (← tag account 129) <= 1) invalid

open DecisionGov.Adapter in
/-- Try the current, then the authority-only config. No mint-only fallback. -/
@[noinline] private def byWindow (pid : Ptr) (cfg : AccountView) : SolanaM Bool := do
  let w ← stackAlloc 152
  let d := dataPtr cfg
  let bump ← loadU8 d 160
  configSeeds w (d+8) (d+72) (d+104)
  check ((← tryFindProgramAddress w 4 pid (w+80) (w+112)) == 0)
  if (← pubkeyEq (w+80) (keyPtr cfg)) && (← loadU8 w 112) == bump then
    return true
  requirePda w 3 pid (keyPtr cfg)
  check ((← loadU8 w 112) == bump)
  return false

open DecisionGov.Adapter in
/-- SPL Transfer (3) and Burn (8) share the same account flags and encoding.
    The signer layout is static at both call sites. -/
@[inline] private def invokeToken (cfg vault other token : AccountView) (op : UInt8)
    (amount : UInt64) (window : Bool) : SolanaM Unit := do
  let b ← stackAlloc 480
  CPI.writeMeta (b+40) vault 1 0
  CPI.writeMeta (b+56) other 1 0
  CPI.writeMeta (b+72) cfg 0 1
  CPI.writeAccountInfo (b+88) vault
  CPI.writeAccountInfo (b+144) other
  CPI.writeAccountInfo (b+200) cfg
  CPI.writeAccountInfo (b+256) token
  storeU8 b 312 op
  storeU64 b 313 amount
  CPI.writeInstruction b (keyPtr token) (b+40) 3 (b+312) 9
  let w := b+328
  let d := dataPtr cfg
  configSeeds w (d+8) (d+72) (d+104)
  seed w (if window then 64 else 48) (d+160) 1
  seed w 136 w (if window then 5 else 4)
  let rc ← sysInvokeSignedC b (b+88) 4 (w+136) 1
  SolanaM.require (rc == 0) rc

@[noinline] private def transferOrBurn (pid : Ptr) (cfg vault other token : AccountView)
    (op : UInt8) (amount : UInt64) : SolanaM Unit := do
  if ← byWindow pid cfg then
    invokeToken cfg vault other token op amount true
  else
    invokeToken cfg vault other token op amount false

section Claim
accounts ClaimRoles := recipient, cfg, proposal, vault, dest, token
open ClaimRoles

@[inline] def payoutEntry (index : UInt32) : UInt64 := 104 + index.toUInt64 * 40

@[inline, dsl_unroll] def claimHandler (index : UInt32) :
    Handler 1 (Fin count) 5 (UInt32 × PayoutData) UInt64 where
  targets := fun _ => proposal
  specs := [(recipient, { signer := true }),
    (cfg, { owner := .program, minSize := 168, magic := some (0, 0x3147464354534944) }),
    (proposal, { owner := .program, writable := true, minSize := payoutEntry index + 40, magic := some (0, 0x3150525054534944) }),
    (dest, { minSize := 165, exactSize := some 165 })]
  read := do
    Query.check ((← ixLen) == 5) badIx
    checkPayoutAccount cfg vault dest token true
    Query.check (← same (.field cfg 120) (.account proposal)) invalid
    Query.check ((← byte proposal 96) <= 1) invalid
    Query.check (← same (.field proposal (payoutEntry index)) (.account recipient)) Err.illegalOwner
    Query.check (← same (.field dest 32) (.account recipient)) invalid
    return (← tag proposal 84, ⟨← word cfg 152, ← word cfg 104,
      ← word proposal (payoutEntry index + 32)⟩)
  compute := fun d => claimAmount index d.1 d.2
  fields := fun _ _ _ _ => Writes.put (payoutEntry index + 32) 0 Writes.nil
  event := fun _ slot amount => ⟨4, slot, index.toUInt64, amount, 0⟩

/-- Rust calls SPL before consuming the entry. Interpose the signed CPI
    between the Handler read/compute phase and its one-word write. -/
def claim (input : Ptr) : SolanaM Unit :=
  unroll_entry [pubkeyFieldNonZero] (GenesisVote.withGenesisAccounts count input fun p => do
    SolanaM.require (p.ix.len == 5) badIx
    let i ← loadU32 p.ix.ptr 1
    let h := claimHandler i
    let d ← h.toUpdateN.read.run p
    let slot ← getClockSlot
    let amount ← (h.compute d slot).run
    transferOrBurn p.pid (p.slot cfg) (p.slot vault) (p.slot dest) (p.slot token) 3 amount
    -- TraceSpillSafe requires a checked input pointer for a dynamic store.
    -- The offset is already bounded by the proposal spec in claimHandler.
    let dst ← inputAddr (dataPtr (p.slot (h.targets 0)) + (payoutEntry i + 32)) 8
    (Writes.put 0 0 Writes.nil).emit dst (h.event d slot amount).emit)

end Claim

section Burn
accounts BurnRoles := cranker, cfg, vault, mint, token
open BurnRoles

@[inline] def burnHandler (_ : UInt64) : Handler 0 (Fin count) 1 PayoutData UInt64 where
  targets := Fin.elim0
  specs := [(cranker, { signer := true }),
    (cfg, { owner := .program, minSize := 168, magic := some (0, 0x3147464354534944) }),
    (vault, { minSize := 165, exactSize := some 165 })]
  read := do
    Query.check ((← ixLen) == 1) badIx
    checkPayoutAccount cfg vault vault token false
    Query.check (← same (.field cfg 8) (.account mint)) invalid
    return ⟨← word cfg 152, ← word cfg 104, ← word vault 64⟩
  compute := burnAmount
  fields := Fin.elim0
  event := fun _ slot amount => ⟨5, slot, amount, 0, 0⟩
  after := fun _ _ amount p => do
    if amount != 0 then
      transferOrBurn p.pid (p.slot cfg) (p.slot vault) (p.slot mint) (p.slot token) 8 amount

def burnUnclaimed (input : Ptr) : SolanaM Unit :=
  unroll_entry [pubkeyFieldNonZero] (GenesisVote.withGenesisAccounts count input fun p =>
    (burnHandler 0).run getClockSlot p)

end Burn
end DecisionGov.Distribution
