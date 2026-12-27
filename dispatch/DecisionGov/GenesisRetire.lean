import DecisionGov.GenesisTrigger
import DecisionGov.GenesisBallot

/-! Genesis Vote tag 7. The pool signs on behalf of the position owner.
    An absent or inactive ballot leaves the proposal completely untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslMultiWrite

accounts Retire := pool, cfg, who, ballot, proposal
open Retire
private abbrev invalid := Err.invalidAccountData

structure TerminalData where
  schedule : Schedule
  configTail : UInt64
  executed : Bool

@[inline, dsl_unroll] def readTerminal : Query (Fin count) 1 TerminalData := do
  let schedule ← readSchedule cfg pool
  let sealed ← byte cfg 257
  let refunds ← byte cfg 258
  Query.check (sealed <= 1 && refunds <= 1 && (sealed == 0 || refunds == 0)) invalid
  return ⟨schedule, ← word cfg 256, sealed == 1⟩

@[inline, dsl_unroll] def terminalFlags (d : TerminalData) (sealed : Bool)
    (slot : UInt64) : Scalar UInt64 := do
  Scalar.require (slot >= d.schedule.endSlot) Err.invalidInstructionData
  let executed := sealed || d.executed
  Scalar.require (executed || slot >= d.schedule.refundSlot) Err.invalidInstructionData
  return (d.configTail &&& 255) ||| (if executed then 256 else 65536)

@[inline] def retireInactive (_ : UInt64) : Handler 1 (Fin count) 1 TerminalData UInt64 where
  targets := fun _ => cfg
  specs := [(pool, { signer := true, minSize := 272, magic := some (0, 0x314c4f4f50425553) }),
    (cfg, { owner := .program, writable := true, minSize := 264, magic := some (0, 0x3147464e4f435647) })]
  read := readTerminal
  compute := fun d => terminalFlags d false
  fields := fun _ _ _ flags => Writes.put 256 flags Writes.nil
  event := fun _ slot flags => ⟨7, slot, flags, 0, 0⟩

structure Retirement where
  terminal : TerminalData
  sealed : Bool
  globalVotes : Tally
  support : Tally
  previous : Tally
  proposalTail : UInt64

structure Retired where
  flags : UInt64
  globalVotes : Tally
  support : Tally

@[inline, dsl_unroll] def retireTallies (d : Retirement) (slot : UInt64) : Scalar Retired := do
  let flags ← terminalFlags d.terminal d.sealed slot
  let support ← retally d.support d.previous 0
  let total ← retally d.globalVotes d.previous 0
  return ⟨flags, total, support⟩

/-- Leave the owner's key and vote nonce intact. As in Ballot::serialize,
    the two trailing reserved words of the current layout are zeroed. -/
@[inline, dsl_unroll] def clearBallot : Writes :=
  Writes.put 40 0 <| Writes.put 48 0 <| Writes.put 56 0 <| Writes.put 64 0 <|
  Writes.put 72 0 <| Writes.put 80 0 <| Writes.put 88 0 <|
  Writes.put 104 0 <| Writes.put 112 0 Writes.nil

@[inline] def retireLive (_ : UInt64) : Handler 3 (Fin count) 1 Retirement Retired where
  targets := vec3 cfg ballot proposal
  distinct := [(cfg, ballot), (cfg, proposal), (ballot, proposal)]
  specs := [(pool, { signer := true, minSize := 272, magic := some (0, 0x314c4f4f50425553) }),
    (cfg, { owner := .program, writable := true, minSize := 264, magic := some (0, 0x3147464e4f435647) }),
    (ballot, { owner := .program, writable := true, minSize := 120, magic := some (0, 0x31544f4c41425647) }),
    (proposal, { owner := .program, writable := true, minSize := 112, magic := some (0, 0x3156504f52505647) })]
  read := do
    let terminal ← readTerminal
    Query.check (← same (.field ballot 40) (.account proposal)) invalid
    Query.check (← same (.field proposal 8) (.account cfg)) invalid
    let executed ← byte proposal 96
    Query.check (executed <= 1) invalid
    return ⟨terminal, executed == 1,
      ⟨← word cfg 208, ← word cfg 216, ← word cfg 200⟩,
      ⟨← word proposal 72, ← word proposal 80, ← word proposal 88⟩,
      ⟨← word ballot 72, ← word ballot 80, ← word ballot 88⟩,
      ← word proposal 104⟩
  compute := retireTallies
  fields := fun i d _ b => vec3
    (Writes.put 200 b.globalVotes.principal <| Writes.put 208 b.globalVotes.lo <|
      Writes.put 216 b.globalVotes.hi <| Writes.put 256 b.flags Writes.nil)
    clearBallot
    (Writes.put 72 b.support.lo <| Writes.put 80 b.support.hi <|
      Writes.put 88 b.support.principal <| Writes.put 104 (d.proposalTail &&& 0xffffffffff) Writes.nil) i
  event := fun d slot b => ⟨7, slot, b.flags, d.previous.principal, b.globalVotes.principal⟩

open LeanSVM.AccountView DecisionGov.Adapter in
/-- These variable-length PDAs and optional accounts are checked before
    selecting the one-target or three-target Handler. -/
@[noinline] def retirementIsLive (pid : Ptr) (c owner b prop : AccountView) : SolanaM Bool := do
  let w ← stackAlloc 152
  let d := dataPtr c
  check ((← AccountView.dataLen c) >= 264)
  configPda w pid (d+8) (d+136) (d+241) (d+249) (keyPtr c)
  check ((← loadU8 d 232) == (← loadU8 w 112))
  ballotPda w pid (keyPtr c) (keyPtr owner) (keyPtr b)
  let len ← AccountView.dataLen b
  if len == 0 then
    check (← DslCreateRecord.systemOwned b)
    return false
  check (len >= 120)
  Adapter.same (ownerPtr b) pid
  let bd := dataPtr b
  check ((← loadU64 bd 0) == 0x31544f4c41425647)
  Adapter.same (bd+8) (keyPtr owner)
  if ((← loadU64 bd 40) ||| (← loadU64 bd 48) ||| (← loadU64 bd 56) ||| (← loadU64 bd 64)) == 0 then
    return false
  check ((← AccountView.dataLen prop) >= 112)
  proposalPda w pid (keyPtr c) (dataPtr prop+40) (keyPtr prop)
  return true

def retireTerminalBallot (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly count (fun i =>
    unroll_entry (withGenesisAccounts count i fun p => do
      if ← retirementIsLive p.pid (p.slot cfg) (p.slot who) (p.slot ballot) (p.slot proposal) then
        (retireLive 0).run getClockSlot p
      else
        (retireInactive 0).run getClockSlot p)) Err.invalidInstructionData input

end DecisionGov.GenesisVote
