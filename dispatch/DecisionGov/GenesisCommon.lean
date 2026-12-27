import DecisionGov.GenesisVote
import LeanSVM.Verify.DslCreateRecordCore

/-! The original vote program uses variable-length seed prefixes. Leave
    the canonical bump at 112 and a signer slice at 136 in a 152-byte buffer.
    The address output at 80 can be reused once the address check succeeds. -/
set_option autoImplicit false
namespace DecisionGov.GenesisVote
open LeanSVM DecisionGov.Adapter
open LeanSVM.Verify.DslCreateRecord

/-- As in create_pda, a fully funded address needs no payer write. Use the
    DSL's rent calculation and System CPI implementation in both cases. -/
@[inline] def allocateGenesis (sysProg payer target : AccountView) (pid : Ptr) (space : UInt64)
    (bound : space ≤ 10240) (signersPtr : Ptr) : SolanaM Unit := do
  let rent ← rentMinimum space bound
  if ← AccountView.isWritable payer then
    allocateRecord sysProg payer target pid rent space signersPtr
  else
    CPI.checkSystemProg sysProg
    check (← AccountView.isWritable target)
    check (!(← pubkeyEq (AccountView.keyPtr payer) (AccountView.keyPtr target)))
    check ((← AccountView.dataLen target) == 0)
    check (← systemOwned target)
    check ((← AccountView.lamports target) >= rent)
    cpiExecAllocate sysProg target space signersPtr
    cpiExecAssign sysProg target pid signersPtr

@[inline] def configSeeds (w mintKey poolKey delayPtr startPtr : Ptr) : SolanaM Unit := do
  storeU64 w 120 0x69666e6f635f7667
  storeU8 w 128 0x67 -- gv_config
  seed w 0 (w+120) 9
  seed w 16 mintKey 32
  seed w 32 poolKey 32
  seed w 48 delayPtr 8
  seed w 64 startPtr 8

@[inline] def configPda (w program mintKey poolKey delayPtr startPtr expected : Ptr) : SolanaM Unit := do
  configSeeds w mintKey poolKey delayPtr startPtr
  requirePda w 5 program expected
  seed w 80 (w+112) 1
  seed w 136 w 6

/-- The Rust CPI signs with the stored bump. Canonical address checks on
    instructions that require one are separate from this signer construction. -/
@[inline] def configSigner (w d : Ptr) : SolanaM Unit := do
  configSeeds w (d+8) (d+136) (d+241) (d+249)
  seed w 80 (d+232) 1
  seed w 136 w 6

@[inline] def proposalPda (w program cfgKey distKey expected : Ptr) : SolanaM Unit := do
  storeU64 w 120 0x6f706f72705f7667
  storeU32 w 128 0x6c6173 -- gv_proposal
  seed w 0 (w+120) 11
  seed w 16 cfgKey 32
  seed w 32 distKey 32
  requirePda w 3 program expected
  seed w 48 (w+112) 1
  seed w 136 w 4

@[inline] def ballotPda (w program cfgKey ownerKey expected : Ptr) : SolanaM Unit := do
  storeU64 w 120 0x6f6c6c61625f7667
  storeU8 w 128 0x74 -- gv_ballot
  seed w 0 (w+120) 9
  seed w 16 cfgKey 32
  seed w 32 ownerKey 32
  requirePda w 3 program expected
  seed w 48 (w+112) 1
  seed w 136 w 4

open LeanSVM.Verify

/-- In particular the reserved key can be the System program. Resolve a
    duplicate index to an earlier full account before reading any fields. -/
@[noinline] private def genesisFullAccount (first slot : AccountView) (index : UInt64) :
    SolanaM AccountView := do
  let marker ← rawLoadU8 slot
  if marker == 255 then return slot
  SolanaM.require (marker.toUInt64 < index) Err.invalidAccountData
  let acc ← Input.skipAccounts first marker.toUInt64
  AccountView.requireNonDup acc
  return acc

@[inline, dsl_unroll] private def genesisSlots (first : AccountView) :
    (n : Nat) → Ptr → UInt64 → ((Fin n → AccountView) → Ptr → SolanaM Unit) → SolanaM Unit
  | 0, cur, _, k => k Fin.elim0 cur
  | n + 1, cur, i, k => do
    let raw ← genesisFullAccount first cur i
    -- Restore the input-region check after resolving a duplicate account.
    let role ← inputAddr raw 10500000
    let next ← AccountView.nextCursor cur
    genesisSlots first n next (i+1) fun rest after => k (Fin.cases role rest) after

/-- Keep the variable number of trailing accounts out of the fixed
    handler's spill analysis. The actual cursor still skips every account. -/
@[noinline] def skipAfter (cur : Ptr) (n : UInt64) : SolanaM Ptr := Input.skipAccounts cur n

@[inline, dsl_unroll] def withGenesisAccounts (n : Nat) (input : Ptr)
    (k : Query.Cursor (Fin n) → SolanaM Unit) : SolanaM Unit := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= UInt64.ofNat n) Err.notEnoughAccountKeys
  genesisSlots (Input.firstAccount input) n (Input.firstAccount input) 0 fun slots cur => do
    let after ← skipAfter cur (num - UInt64.ofNat n)
    let len ← rawLoadU64 after
    k (Query.Cursor.fixed slots ⟨after + 8, len⟩ (after + 8 + len))

end DecisionGov.GenesisVote
