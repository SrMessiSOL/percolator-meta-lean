import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslCreateRecordCore
import DecisionGov.AccountKeys

/-! System allocation and account parsing shared by Genesis Vote and Distribution. -/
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
