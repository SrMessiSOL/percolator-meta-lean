import DecisionGov.Adapter

/-! Local test callee for the v16 InitMarket CPI. This records the actual
    signer and mint and can deliberately reject after writing. It cannot
    initialize a real market and is never a production dependency. -/
set_option autoImplicit false
namespace DecisionGov.InitProbeProgram
open LeanSVM LeanSVM.AccountView
open Adapter (check same)

def dispatch (input : Ptr) : SolanaM Unit := do
  check ((← Input.numAccounts input) == 3)
  let (controller,market,mint,ix,program) ← Input.parse3 input
  AccountView.requireNonDup controller
  AccountView.requireNonDup market
  AccountView.requireNonDup mint
  check ((← isSigner controller) && !(← isWritable controller))
  check ((← isSigner market) && (← isWritable market))
  check (!(← isSigner mint) && !(← isWritable mint))
  same (ownerPtr market) program
  check ((← dataLen market) == 80)
  check (ix.len == 9)
  check ((← loadU8 ix.ptr 0) == 0)
  let value ← loadU64 ix.ptr 1
  pubkeyCopy (dataPtr market) (keyPtr controller)
  pubkeyCopy (dataPtr market + 32) (keyPtr mint)
  writeDataU64 market 64 value
  writeDataU64 market 72 1
  check (value != 0)

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end DecisionGov.InitProbeProgram
