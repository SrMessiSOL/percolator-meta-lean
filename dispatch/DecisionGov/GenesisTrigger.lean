import DecisionGov.GenesisAddresses
import LeanSVM.Verify.DslBranch

/-! Genesis Vote tag 4. Voting closes at endSlot and sealing closes at
    refundSlot. The terminal ballot handler uses the same schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslGenericEntry

structure Schedule where
  endSlot : UInt64
  refundSlot : UInt64

private abbrev invalid := Err.invalidAccountData

@[inline, dsl_unroll] def readSchedule {ι : Type} (cfg pool : ι) : Query ι 1 Schedule := do
  Query.check ((← ixLen) == 1) Err.invalidInstructionData
  Query.check (← same (.account pool) (.field cfg 136)) invalid
  Query.check (← same (.owner pool) (.field cfg 104)) invalid
  let deadline ← word pool 240
  let window ← word pool 248
  let start ← word pool 256
  let delay ← word pool 264
  let finish ← word cfg 233
  Query.check (window != 0 && window <= delay) invalid
  Query.check (start == (← word cfg 249) && delay == (← word cfg 241)) invalid
  Query.check (deadline >= start && start + window == deadline) invalid
  Query.check (finish >= start && start + delay == finish) invalid
  Query.check (finish + window >= finish) invalid
  return ⟨finish, finish + window⟩

accounts Trigger := cranker, cfg, proposal, distribution, distCfg, distProp, pool
open Trigger

structure TriggerData where
  schedule : Schedule
  live : UInt64
  voted : UInt64
  support : UInt64
  configTail : UInt64
  proposalFlags : UInt64
  proposalTail : UInt64

/-- Compare with floor(n/2) to implement Rust's u128 doubling on u64
    inputs, including values above the u64 midpoint. -/
@[inline, dsl_unroll] def canSeal (d : TriggerData) (slot : UInt64) : Scalar Unit := do
  Scalar.require (slot >= d.schedule.endSlot && slot < d.schedule.refundSlot) Err.invalidInstructionData
  Scalar.require (d.voted > (d.live >>> 1)) Err.invalidInstructionData
  Scalar.require (d.support > (d.voted >>> 1)) Err.invalidInstructionData

open LeanSVM.AccountView in
@[noinline] def sealWinner (cfg dist cfgOut proposalOut : AccountView) : SolanaM Unit := do
  let w ← stackAlloc 416
  CPI.writeMeta (w+40) cfg 0 1
  CPI.writeMeta (w+56) cfgOut 1 0
  CPI.writeMeta (w+72) proposalOut 1 0
  CPI.writeAccountInfo (w+88) cfg
  CPI.writeAccountInfo (w+144) cfgOut
  CPI.writeAccountInfo (w+200) proposalOut
  storeU8 w 256 3 -- DIST_IX_SEAL_WINNER
  configSigner (w+264) (dataPtr cfg)
  CPI.writeInstruction w (keyPtr dist) (w+40) 3 (w+256) 1
  let rc ← sysInvokeSignedC w (w+88) 3 (w+400) 1
  SolanaM.require (rc == 0) rc

@[inline] def triggerHandler (_ : UInt64) : Handler 2 (Fin count) 1 TriggerData Unit where
  targets := DslBranch.vec2 cfg proposal
  distinct := [(cfg, proposal)]
  specs := [(cranker, { signer := true }),
    (cfg, { owner := .program, writable := true, minSize := 264, magic := some (0, 0x3147464e4f435647) }),
    (proposal, { owner := .program, writable := true, minSize := 112, magic := some (0, 0x3156504f52505647) }),
    (distProp, { minSize := 96 }), (pool, { minSize := 272, magic := some (0, 0x314c4f4f50425553) })]
  read := do
    let schedule ← readSchedule cfg pool
    Query.check (← same (.field proposal 8) (.account cfg)) invalid
    Query.check ((← byte proposal 96) == 0) invalid
    Query.check ((← byte cfg 257) == 0 && (← byte cfg 258) == 0) invalid
    Query.check (← same (.account distribution) (.field cfg 40)) invalid
    Query.check (← same (.account distCfg) (.field cfg 72)) invalid
    Query.check (← same (.account distProp) (.field proposal 40)) invalid
    Query.check ((← tag distProp 84) == (← tag proposal 97)) invalid
    Query.check ((← word distProp 88) == (← word proposal 101)) invalid
    return ⟨schedule, ← word pool 80, ← word cfg 200, ← word proposal 88,
      ← word cfg 256, ← word proposal 96, ← word proposal 104⟩
  compute := canSeal
  fields := fun i d _ _ => DslBranch.vec2
    (Writes.put 256 ((d.configTail &&& 255) ||| 256) Writes.nil)
    (Writes.put 96 (d.proposalFlags ||| 1) <|
      Writes.put 104 (d.proposalTail &&& 0xffffffffff) Writes.nil) i
  event := fun d slot _ => ⟨4, slot, d.live, d.voted, d.support⟩
  after := fun _ _ _ p => sealWinner (p.slot cfg) (p.slot distribution) (p.slot distCfg) (p.slot distProp)

def trigger (input : Ptr) : SolanaM Unit :=
  unroll_entry (withGenesisAccounts count input fun p => (triggerHandler 0).run getClockSlot p)

end DecisionGov.GenesisVote
