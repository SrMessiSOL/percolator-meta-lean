import LeanSVM.CPI
import DecisionGov.SubledgerProgram

/-! Controller InitMarket path for the Rust v16 wire. The controller signs
    for the canonical PDA. Validation of the forwarded initialization body
    belongs to the selected executable market program. -/
set_option autoImplicit false
namespace DecisionGov.MarketProgram
open LeanSVM LeanSVM.AccountView
open Adapter (seed check same)

@[inline] def retiredGuard (w : Ptr) (market target marker : AccountView) : SolanaM Unit := do
  -- The original retired_market_address uses the declared controller id.
  storeU64 w 120 0x2d64657269746572
  storeU64 w 128 0x74656b72616d
  storeU64 w 136 0x026242a3ec53342b
  storeU64 w 144 0xca438108d8f64c3d
  storeU64 w 152 0x1363e6423604004c
  storeU64 w 160 0xfa00ec1ce72ccdf2
  seed w 0 (w+120) 14
  seed w 16 (keyPtr target) 32
  seed w 32 (keyPtr market) 32
  Adapter.requirePda w 3 (w+136) (keyPtr marker)
  -- Init rejects both valid retirement markers and malformed ones.
  check ((← dataLen marker) == 0)
  check (!(← SubledgerProgram.nonzero (ownerPtr marker)))

@[inline] def info (w i : Ptr) (a : AccountView) (write sign : UInt8) : SolanaM Unit := do
  CPI.writeMeta (w+40+i*16) a write sign
  CPI.writeAccountInfo (w+88+i*56) a

def dispatch (input : Ptr) : SolanaM Unit := do
  SolanaM.require ((← Input.numAccounts input) == 7) Err.invalidInstructionData
  let (payer,govSlot,controller,market,mint,target,marker,ix,program) ← Input.parse7 input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  SolanaM.require ((← loadU8 ix.ptr 0) == 1 && (← loadU8 ix.ptr 1) == 0) Err.invalidInstructionData
  AccountView.requireNonDup payer
  let governance ← AccountView.resolveDup govSlot 0 payer
  AccountView.requireNonDup controller
  AccountView.requireNonDup market
  AccountView.requireNonDup mint
  AccountView.requireNonDup target
  AccountView.requireNonDup marker
  SolanaM.require ((← isSigner payer) && (← isSigner market)) Err.missingRequiredSignature
  check ((← isWritable market) && (← isExecutable target))
  same (ownerPtr market) (keyPtr target)
  let w ← stackAlloc 416
  retiredGuard w market target marker
  -- Scratch 0..255 is reused for three metas and three CPI infos.
  -- 256..335 holds five seed descriptors. The signer descriptor is at 336.
  storeU64 w 352 0x632d74656b72616d
  storeU64 w 360 0x656c6c6f72746e6f
  storeU64 w 368 0x72
  seed w 256 (w+352) 17
  seed w 272 (keyPtr governance) 32
  seed w 288 (keyPtr market) 32
  seed w 304 (keyPtr target) 32
  check ((← tryFindProgramAddress (w+256) 4 program (w+376) (w+408)) == 0)
  same (w+376) (keyPtr controller)
  seed w 320 (w+408) 1
  seed w 336 (w+256) 5
  info w 0 controller 0 1
  info w 1 market 1 1
  info w 2 mint 0 0
  CPI.writeInstruction w (keyPtr target) (w+40) 3 (ix.ptr+1) (ix.len-1)
  let status ← sysInvokeSignedC w (w+88) 3 (w+336) 1
  SolanaM.require (status == 0) status

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end DecisionGov.MarketProgram
