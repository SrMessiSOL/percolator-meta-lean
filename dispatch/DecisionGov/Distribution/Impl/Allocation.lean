import DecisionGov.Distribution.Impl.Common
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslPubkeyQuery

/-! AppendEntries and SealWinner share the three-account wire layout.
    Only the variable-length entry array needs code outside the DSL's
    fixed-offset records. Parse the cursor once, before any resize. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace DecisionGov.Distribution
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry
open DecisionGov.GenesisVote (withGenesisAccounts)

accounts Allocation := actor, cfg, proposal
open Allocation

private abbrev invalid := Err.invalidInstructionData
private abbrev configRecord (write : Bool) : AccountSpec (Fin count) :=
  { owner := .program, writable := write, minSize := 168, magic := some (0, 0x3147464354534944) }
private abbrev proposalRecord : AccountSpec (Fin count) :=
  { owner := .program, writable := true, minSize := 104, magic := some (0, 0x3150525054534944) }

structure Candidate where
  authorized : Bool
  bound : Bool
  decided : Bool
  entries : UInt32
  amount : UInt64
  supply : UInt64
  winner : Pubkey
  bump : UInt8

@[inline, dsl_unroll] def sealHandler (_ : UInt64) : Handler 2 (Fin count) 1 Candidate Unit where
  targets := DslBranch.vec2 cfg proposal
  distinct := [(cfg, proposal)]
  specs := [(cfg, configRecord true), (proposal, proposalRecord)]
  read := do
    Query.check ((← ixLen) == 1) invalid
    Query.check ((← byte proposal 96) <= 1) Err.invalidAccountData
    return ⟨(← signer actor) && (← same (.account actor) (.field cfg 72)),
      ← same (.field proposal 8) (.account cfg), ← pubkeyFieldNonZero cfg 120,
      ← tag proposal 84, ← word proposal 88, ← word cfg 112, ← readKey proposal, ← byte cfg 160⟩
  compute := fun d _ => do
    Scalar.require d.authorized Err.missingRequiredSignature
    Scalar.require (d.bound && d.entries != 0) Err.invalidAccountData
    Scalar.require (!d.decided && d.amount <= d.supply) invalid
  fields := fun i d slot _ => DslBranch.vec2
    (putPubkey 120 d.winner <| Writes.put 152 slot <| Writes.put 160 d.bump.toUInt64 Writes.nil)
    (Writes.put 96 1 Writes.nil) i
  event := fun d slot _ => ⟨3, slot, d.entries.toUInt64, d.amount, d.supply⟩

def sealWinner (input : Ptr) : SolanaM Unit :=
  unroll_entry [putPubkey, pubkeyFieldNonZero, readKey]
    (withGenesisAccounts count input fun p => (sealHandler 0).run getClockSlot p)

structure Batch where
  count : UInt32
  amount : UInt64

structure Book where
  creator : Bool
  bound : Bool
  decided : Bool
  sealed : Bool
  capacity : UInt32
  entries : UInt32
  total : UInt64
  supply : UInt64

structure Totals where
  entries : UInt64
  amount : UInt64

/-- Append the already validated wire entries. Reallocation in the Solana
    input area is limited to 10 KiB of growth relative to the initial
    account length. Never shrink a proposal with existing spare space. -/
@[noinline] def appendTail (acc : AccountView) (src first n : UInt64) : SolanaM Unit := do
  let len ← AccountView.dataLen acc
  let off := 104 + first * 40
  let bytes := n * 40
  let required := off + bytes
  -- A single CPI instruction carries at most 10 KiB, including its header.
  -- Give the syscall checker a fixed upper bound on its destination span.
  SolanaM.require (bytes <= 10240) invalid
  SolanaM.require (required <= len + 10240) invalid
  if required > len then storeU64 acc ABI.accDataLenOffset required
  if bytes != 0 then
    let dst ← inputAddr (AccountView.dataPtr acc + off) 10240
    memcpy dst src bytes

@[inline, dsl_unroll] def appendHandler (b : Batch) : Handler 1 (Fin count) 5 Book Totals where
  targets := fun _ => proposal
  specs := [(cfg, configRecord false), (proposal, proposalRecord)]
  read := do
    Query.check ((← byte proposal 96) <= 1) Err.invalidAccountData
    return ⟨(← signer actor) && (← same (.account actor) (.field proposal 48)),
      ← same (.field proposal 8) (.account cfg), ← pubkeyFieldNonZero cfg 120,
      (← byte proposal 96) == 1, ← tag proposal 80, ← tag proposal 84,
      ← word proposal 88, ← word cfg 112⟩
  compute := fun d _ => do
    Scalar.require d.creator Err.missingRequiredSignature
    Scalar.require d.bound Err.invalidAccountData
    Scalar.require (!d.decided && !d.sealed) invalid
    let n := d.entries.toUInt64 + b.count.toUInt64
    Scalar.require (n <= d.capacity.toUInt64) invalid
    let total := d.total + b.amount
    Scalar.require (total >= d.total) Err.arithmeticOverflow
    Scalar.require (b.count == 0 || total <= d.supply) invalid
    return ⟨n, total⟩
  fields := fun _ d _ next =>
    Writes.put 80 (d.capacity.toUInt64 ||| (next.entries <<< 32)) <|
    Writes.put 88 next.amount <| Writes.put 96 0 Writes.nil
  event := fun _ _ next => ⟨2, next.entries, next.amount, b.count.toUInt64, b.amount⟩
  after := fun d _ _ p =>
    appendTail (p.slot proposal) (p.ix.ptr+5) d.entries.toUInt64 b.count.toUInt64

/-- One checked pass over the (key, amount) pairs. The exact wire length
    is checked before starting the loop. All amounts are positive, so
    checking the final sum against supply suffices for every prefix.
    Index from a fixed base so spill analysis need not track a moving
    input pointer around the loop. The copy keeps the wire order. -/
@[noinline] def sumEntries (base n total : UInt64) : SolanaM UInt64 := do
  if _h : n = 0 then return total
  else
    let src := base + (n-1)*40
    let key := (← loadU64 src 0) ||| (← loadU64 src 8) ||| (← loadU64 src 16) ||| (← loadU64 src 24)
    let amount ← loadU64 src 32
    SolanaM.require (key != 0 && amount != 0) invalid
    SolanaM.require (total + amount >= total) Err.arithmeticOverflow
    sumEntries base (n-1) (total+amount)
termination_by n.toNat
decreasing_by
  have hn : n.toNat ≠ 0 := fun hz => _h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

def appendEntries (input : Ptr) : SolanaM Unit :=
  unroll_entry [pubkeyFieldNonZero] (withGenesisAccounts count input fun p => do
    SolanaM.require (p.ix.len >= 5) invalid
    let n ← loadU32 p.ix.ptr 1
    SolanaM.require (p.ix.len == 5 + n.toUInt64 * 40) invalid
    let value ← sumEntries (p.ix.ptr+5) n.toUInt64 0
    (appendHandler ⟨n, value⟩).run (pure 0) p)

end DecisionGov.Distribution
