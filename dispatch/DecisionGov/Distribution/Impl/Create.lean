import DecisionGov.Distribution.Impl.Common
import LeanSVM.Verify.DslPubkeyQuery

/-! Distribution 0 and 1. The same cursor spans the authorization Handler,
    signed System allocation and initialization Handler. Re-parsing would
    advance past the new record size instead of the original empty account. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace DecisionGov.Distribution
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry
open DecisionGov.GenesisVote (allocateGenesis withGenesisAccounts)

private abbrev invalid := Err.invalidAccountData
accounts InitAccounts := payer, mint, cfg, vault, authority, sys
accounts CreateAccounts := creator, cfg, proposal, sys

section
open InitAccounts

@[inline] def writeConfig (window supply : UInt64) (bump : UInt8) :
    Handler 1 (Fin count) 17 (Pubkey × Pubkey × Pubkey) Unit where
  targets := fun _ => cfg
  specs := [(cfg, { writable := true, owner := .program, minSize := 168, exactSize := some 168 })]
  read := do return (← readKey mint, ← readKey vault, ← readKey authority)
  compute := fun _ _ => pure ()
  fields := fun _ keys _ _ =>
    Writes.put 0 0x3147464354534944 <| putPubkey 8 keys.1 <| putPubkey 40 keys.2.1 <|
    putPubkey 72 keys.2.2 <| Writes.put 104 window <| Writes.put 112 supply <|
    putPubkey 120 Pubkey.zero <| Writes.put 152 0 <| Writes.put 160 bump.toUInt64 Writes.nil
  event := fun _ _ _ => ⟨0, window, supply, 0, 0⟩

/-- SPL Pack checks all COption discriminants, including the three
    optional fields whose values are immaterial to the vault check. -/
@[inline] def initHandler (window supply : UInt64) :
    Handler 0 (Fin count) 17 (UInt64 × UInt64) Unit where
  targets := Fin.elim0
  specs := [(payer, { signer := true }), (cfg, { writable := true, exactSize := some 0 }),
    (mint, { minSize := 82, exactSize := some 82 }), (vault, { minSize := 165, exactSize := some 165 })]
  read := do
    requireKeyIsZero (.account sys) Err.incorrectProgramId
    requireKeyEqConst (.owner mint) splTokenProgId Err.illegalOwner
    requireKeyEqConst (.owner vault) splTokenProgId Err.illegalOwner
    Query.check ((← byte mint 45) == 1 && (← tag mint 0) == 0 && (← tag mint 46) == 0) invalid
    Query.check ((← byte vault 108) == 1 && (← tag vault 72) <= 1 &&
      (← tag vault 109) <= 1 && (← tag vault 129) <= 1) invalid
    Query.check (← same (.field vault 0) (.account mint)) invalid
    Query.check (← same (.field vault 32) (.account cfg)) invalid
    return (← word mint 36, ← word vault 64)
  compute := fun amounts _ => do
    Scalar.require (window != 0 && supply != 0) Err.invalidInstructionData
    Scalar.require (amounts.1 == supply) invalid
    Scalar.require (amounts.2 >= supply) Err.insufficientFunds
  fields := Fin.elim0
  after := fun _ _ _ p => do
    let w ← stackAlloc 152
    configSeeds w (AccountView.keyPtr (p.slot mint)) (AccountView.keyPtr (p.slot authority)) (p.ix.ptr+1)
    Adapter.requirePda w 4 p.pid (AccountView.keyPtr (p.slot cfg))
    Adapter.seed w 64 (w+112) 1
    Adapter.seed w 136 w 5
    let bump ← loadU8 w 112
    allocateGenesis (p.slot sys) (p.slot payer) (p.slot cfg) p.pid 168 (by decide) (w+136)
    (writeConfig window supply bump).run (pure 0) p
  event := fun _ _ _ => ⟨0, window, supply, 0, 0⟩

def initConfig (input : Ptr) : SolanaM Unit :=
  unroll_entry (withGenesisAccounts count input fun p => do
    SolanaM.require (p.ix.len == 17) Err.invalidInstructionData
    let window ← loadU64 p.ix.ptr 1
    let supply ← loadU64 p.ix.ptr 9
    (initHandler window supply).run (pure 0) p)
end

section
open CreateAccounts

@[inline] def writeProposal (id : UInt64) (capacity : UInt32) :
    Handler 1 (Fin count) 13 (Pubkey × Pubkey) Unit where
  targets := fun _ => proposal
  specs := [(proposal, { writable := true, owner := .program, minSize := 104, exactSize := some 104 })]
  read := do return (← readKey cfg, ← readKey creator)
  compute := fun _ _ => pure ()
  fields := fun _ keys _ _ =>
    Writes.put 0 0x3150525054534944 <| putPubkey 8 keys.1 <| Writes.put 40 id <|
    putPubkey 48 keys.2 <| Writes.put 80 capacity.toUInt64 <| Writes.put 88 0 <| Writes.put 96 0 Writes.nil
  event := fun _ _ _ => ⟨1, id, capacity.toUInt64, 0, 0⟩

/-- Charge rent for the header and all future entries, but allocate just
    the header now. The SDK's zero-byte minimum prices the 128-byte overhead
    at the active exemption rate, including the Rent sysvar's multiplier. -/
@[inline] def finalRent (emptyRent : UInt64) (capacity : UInt32) : UInt64 :=
  (emptyRent / 128) * (128 + 104 + 40 * capacity.toUInt64)

@[noinline] private def reserveRent (system payer target : AccountView) (capacity : UInt32) :
    SolanaM Unit := do
  CPI.checkSystemProg system
  let rent := finalRent (← DslCreateRecord.rentMinimum 0 (by decide)) capacity
  if (← AccountView.lamports target) < rent then
    SolanaM.require (← AccountView.isWritable payer) invalid
    DslCreateRecord.fundRecord system payer target rent

@[inline] def createHandler (id : UInt64) (capacity : UInt32) :
    Handler 0 (Fin count) 13 Unit Unit where
  targets := Fin.elim0
  specs := [(creator, { signer := true }),
    (cfg, { owner := .program, minSize := 168, magic := some (0, 0x3147464354534944) }),
    (proposal, { writable := true, exactSize := some 0 })]
  read := requirePubkeyFieldIsZero cfg 120 Err.invalidInstructionData
  compute := fun _ _ => Scalar.require (0 < capacity && capacity <= 10000) Err.invalidInstructionData
  fields := Fin.elim0
  after := fun _ _ _ p => do
    let w ← stackAlloc 152
    storeU64 w 120 0x6f72705f74736964
    storeU32 w 128 0x61736f70
    storeU8 w 132 0x6c -- dist_proposal
    Adapter.seed w 0 (w+120) 13
    Adapter.seed w 16 (AccountView.keyPtr (p.slot cfg)) 32
    Adapter.seed w 32 (p.ix.ptr+1) 8
    Adapter.requirePda w 3 p.pid (AccountView.keyPtr (p.slot proposal))
    Adapter.seed w 48 (w+112) 1
    Adapter.seed w 136 w 4
    reserveRent (p.slot sys) (p.slot creator) (p.slot proposal) capacity
    allocateGenesis (p.slot sys) (p.slot creator) (p.slot proposal) p.pid 104 (by decide) (w+136)
    (writeProposal id capacity).run (pure 0) p
  event := fun _ _ _ => ⟨1, id, capacity.toUInt64, 0, 0⟩

def createProposal (input : Ptr) : SolanaM Unit :=
  unroll_entry (withGenesisAccounts count input fun p => do
    SolanaM.require (p.ix.len == 13) Err.invalidInstructionData
    let id ← loadU64 p.ix.ptr 1
    let capacity ← loadU32 p.ix.ptr 9
    (createHandler id capacity).run (pure 0) p)
end

end DecisionGov.Distribution
