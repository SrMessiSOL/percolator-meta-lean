import DecisionGov.GenesisAddresses
import LeanSVM.Verify.DslPubkeyQuery

/-! Genesis Vote create instructions. Validate the inputs before the System
    calls, then run a write handler on the newly allocated PDA. Keep the
    original account cursor across allocation, which changes the data length. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry

private abbrev invalid := Err.invalidAccountData

accounts InitRoles := payer, mint, cfg, dist, distCfg, sub, pool, reserved, sys
accounts RegisterRoles := payer, cfg, proposal, distProposal, distCfg, sys

section Init
open InitRoles

-- D1str1but1on11111111111111111111111111111111
private abbrev distributionId : Pubkey :=
  ⟨0x722ff480fcc985b2, 0x7009078559f86974, 0x6d8fbce1f9772b4e, 0x114baa32⟩

structure ConfigKeys where
  coin : Pubkey
  distribution : Pubkey
  distributionConfig : Pubkey
  subledger : Pubkey
  subledgerPool : Pubkey
  reservedKey : Pubkey

/-- Rust packs the bump at 232 and the three unaligned u64s at 233, 241
    and 249. Clear all tallies, terminal flags and padding on creation. -/
@[inline] def writeConfig (delay start : UInt64) (bump : UInt8) :
    Handler 1 (Fin count) 1 ConfigKeys Unit where
  targets := fun _ => cfg
  specs := [(cfg, { writable := true, owner := .program, minSize := 264, exactSize := some 264 })]
  read := do
    return ⟨← readKey mint, ← readKey dist, ← readKey distCfg, ← readKey sub,
      ← readKey pool, ← readKey reserved⟩
  compute := fun _ _ => Pure.pure ()
  fields := fun _ keys _ _ =>
    let deadline := start + delay
    Writes.put 0 0x3147464e4f435647 <|
    putPubkey 8 keys.coin <|
    putPubkey 40 keys.distribution <|
    putPubkey 72 keys.distributionConfig <|
    putPubkey 104 keys.subledger <|
    putPubkey 136 keys.subledgerPool <|
    putPubkey 168 keys.reservedKey <|
    Writes.put 200 0 <| Writes.put 208 0 <| Writes.put 216 0 <| Writes.put 224 0 <|
    Writes.put 232 (bump.toUInt64 ||| (deadline <<< 8)) <|
    Writes.put 240 ((deadline >>> 56) ||| (delay <<< 8)) <|
    Writes.put 248 ((delay >>> 56) ||| (start <<< 8)) <|
    Writes.put 256 (start >>> 56) Writes.nil
  event := fun _ slot _ => ⟨0, slot, start, delay, start + delay⟩

/-- The pool holds collateral, so only its vote authority, program and
    discriminator are checked. COIN is bound via the distribution config. -/
@[inline] def initHandler (delay start : UInt64) : Handler 0 (Fin count) 1 Unit Unit where
  targets := Fin.elim0
  specs := [(payer, { signer := true }), (cfg, { writable := true, exactSize := some 0 }),
    (distCfg, { minSize := 104, magic := some (0, 0x3147464354534944) }),
    (pool, { minSize := 192, magic := some (0, 0x314c4f4f50425553) })]
  read := do
    requireKeyEqConst (.account dist) distributionId
    Query.check (← same (.owner distCfg) (.account dist)) invalid
    Query.check (← same (.field distCfg 8) (.account mint)) invalid
    Query.check (← same (.field distCfg 72) (.account cfg)) invalid
    Query.check (← same (.owner pool) (.account sub)) invalid
    Query.check (← same (.field pool 160) (.account cfg)) invalid
  compute := fun _ slot =>
    Scalar.require (delay != 0 && start + delay >= start && start + delay > slot) Err.invalidInstructionData
  fields := Fin.elim0
  after := fun _ slot _ p => do
    let w ← stackAlloc 168
    storeU64 w 152 delay
    storeU64 w 160 start
    configPda w p.pid (AccountView.keyPtr (p.slot mint)) (AccountView.keyPtr (p.slot pool))
      (w+152) (w+160) (AccountView.keyPtr (p.slot cfg))
    let bump ← loadU8 w 112
    allocateGenesis (p.slot sys) (p.slot payer) (p.slot cfg) p.pid 264 (by decide) (w+136)
    (writeConfig delay start bump).run (pure slot) p
  event := fun _ slot _ => ⟨0, slot, start, delay, start + delay⟩

/-- Only the empty schedule or a pair of little-endian words is allowed. -/
def initConfig (input : Ptr) : SolanaM Unit :=
  unroll_entry (withGenesisAccounts count input fun p => do
    let n := p.ix.len
    SolanaM.require (n == 1 || n == 17) Err.invalidInstructionData
    let delay ← if n == 1 then pure 38880000 else loadU64 p.ix.ptr 1
    let start ← if n == 1 then pure 0 else loadU64 p.ix.ptr 9
    (initHandler delay start).run getClockSlot p)
end Init

section Register
open RegisterRoles

structure Snapshot where
  entries : UInt32
  amount : UInt64

/-- Rust leaves the execution flag at 96 clear. The entry count starts at
    97 and the snapshot total at 101, straddling two aligned words. -/
@[inline] def writeProposal (s : Snapshot) : Handler 1 (Fin count) 1 (Pubkey × Pubkey) Unit where
  targets := fun _ => proposal
  specs := [(proposal, { writable := true, owner := .program, minSize := 112, exactSize := some 112 })]
  read := do return (← readKey cfg, ← readKey distProposal)
  compute := fun _ _ => Pure.pure ()
  fields := fun _ keys _ _ =>
    Writes.put 0 0x3156504f52505647 <|
    putPubkey 8 keys.1 <| putPubkey 40 keys.2 <|
    Writes.put 72 0 <| Writes.put 80 0 <| Writes.put 88 0 <|
    Writes.put 96 ((s.entries.toUInt64 <<< 8) ||| (s.amount <<< 40)) <|
    Writes.put 104 (s.amount >>> 24) Writes.nil
  event := fun _ slot _ => ⟨2, slot, s.entries.toUInt64, s.amount, 0⟩

/-- Only the creator can register a proposal with all slots filled and
    exactly the configured supply. Registration has no schedule gate. -/
@[inline] def registerHandler (_ : UInt64) : Handler 0 (Fin count) 1 Snapshot Unit where
  targets := Fin.elim0
  specs := [(payer, { signer := true }),
    (cfg, { owner := .program, minSize := 264, magic := some (0, 0x3147464e4f435647) }),
    (proposal, { writable := true, exactSize := some 0 }),
    (distProposal, { minSize := 96, magic := some (0, 0x3150525054534944) }),
    (distCfg, { minSize := 120, magic := some (0, 0x3147464354534944) })]
  read := do
    let sealed ← byte cfg 257
    let refunds ← byte cfg 258
    Query.check (sealed <= 1 && refunds <= 1 && (sealed == 0 || refunds == 0)) invalid
    Query.check (← same (.field cfg 72) (.account distCfg)) invalid
    Query.check (← same (.field cfg 40) (.owner distCfg)) invalid
    Query.check (← same (.field cfg 40) (.owner distProposal)) Err.illegalOwner
    Query.check (← same (.field distProposal 8) (.account distCfg)) invalid
    Query.check (← same (.field distProposal 48) (.account payer)) Err.illegalOwner
    let entries ← tag distProposal 84
    let amount ← word distProposal 88
    Query.check (entries != 0 && entries == (← tag distProposal 80)) invalid
    Query.check (amount == (← word distCfg 112)) invalid
    return ⟨entries, amount⟩
  compute := fun _ _ => Pure.pure ()
  fields := Fin.elim0
  after := fun s slot _ p => do
    let w ← stackAlloc 152
    proposalPda w p.pid (AccountView.keyPtr (p.slot cfg)) (AccountView.keyPtr (p.slot distProposal))
      (AccountView.keyPtr (p.slot proposal))
    allocateGenesis (p.slot sys) (p.slot payer) (p.slot proposal) p.pid 112 (by decide) (w+136)
    (writeProposal s).run (pure slot) p
  event := fun s slot _ => ⟨2, slot, s.entries.toUInt64, s.amount, 0⟩

/-- Like Rust this consumes only the opcode, ignoring trailing data. -/
def registerProposal (input : Ptr) : SolanaM Unit :=
  unroll_entry (withGenesisAccounts count input fun p => (registerHandler 0).run (pure 0) p)
end Register
end DecisionGov.GenesisVote
