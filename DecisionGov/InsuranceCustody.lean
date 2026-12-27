import DecisionGov.InsuranceSetup

/-! Subledger tag 8 forwards the current principal to the fixed TWAP receiver.
    The pool PDA signs only the custody transfer. TWAP checks the Squads vault,
    the recovery binding and the market before rotating any role. -/
set_option autoImplicit false
namespace DecisionGov.InsuranceCustody
open LeanSVM LeanSVM.AccountView
open Adapter (check same)
open InsurancePoolProgram (preparePool info)

@[noinline] def transfer (input : Ptr) : SolanaM Unit := do
  check ((← Input.numAccounts input) == 7)
  let (vault,pool,cfg,authority,market,engine,twap,ix,program) ← Input.parse7 input
  check (ix.len == 1)
  check ((← loadU8 ix.ptr 0) == 8)
  AccountView.requireNonDup vault
  AccountView.requireNonDup cfg
  AccountView.requireNonDup authority
  AccountView.requireNonDup market
  AccountView.requireNonDup engine
  AccountView.requireNonDup twap
  check (← isExecutable twap)
  -- TwapBuyBurn11111111111111111111111111111111
  let key := keyPtr twap
  check ((← loadU64 key 0) == 0x8570930c77d1e606)
  check ((← loadU64 key 8) == 0x23b87b583d32639f)
  check ((← loadU64 key 16) == 0x03bb2ed80f6bb21c)
  check ((← loadU64 key 24) == 0xa73eb73d)
  SubledgerProgram.poolHeader pool program
  check ((← dataLen pool) == 272)
  let principal ← readDataU64 pool 80
  -- Policy 1 permits a leftover pricing reserve only when all claims are gone.
  check ((← readDataU8 pool 88) == 0 || principal == 0)
  same (dataPtr pool+96) (keyPtr market)
  same (dataPtr pool+128) (keyPtr engine)
  let w ← stackAlloc 760
  preparePool w pool program
  info w 0 vault 0 (if ← isSigner vault then 1 else 0)
  info w 1 pool 0 1
  info w 2 cfg 1 0
  info w 3 authority 0 0
  info w 4 market 1 0
  info w 5 engine 0 0
  storeU8 w 472 15
  storeU64 w 473 principal
  storeU64 w 481 0
  CPI.writeInstruction w key (w+40) 6 (w+472) 17
  let status ← sysInvokeSignedC w (w+136) 6 (w+688) 1
  SolanaM.require (status == 0) status

end DecisionGov.InsuranceCustody
