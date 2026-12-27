import DecisionGov.Adapter

/-! Original subledger instruction subset, revision d1a147c. This program
    updates the lock bit and checks owner claims. It does not hold funds.
    The host bank must supply the same owner program id used for the pool. -/
set_option autoImplicit false
namespace DecisionGov.SubledgerProgram
open LeanSVM LeanSVM.AccountView
open Adapter (check same seed)

@[inline] def nonzero (p : Ptr) : SolanaM Bool := do
  return ((← loadU64 p 0) ||| (← loadU64 p 8) ||| (← loadU64 p 16) ||| (← loadU64 p 24)) != 0

@[inline] def poolHeader (p : AccountView) (program : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup p
  SolanaM.require (← pubkeyEq (ownerPtr p) program) Err.illegalOwner
  let size ← dataLen p
  -- A 96-byte own-vault pool lacks the mandatory Percolator program.
  check (size == 160 || size == 192 || size == 208 || size == 216 || size == 240 ||
         size == 256 || size == 264 || size >= 272)
  check ((← readDataU64 p 0) == 0x314c4f4f50425553)
  check ((← readDataU8 p 88) <= 1 && (← readDataU8 p 90) <= 1)
  check (← nonzero (dataPtr p + 128))

/-- Compare both the canonical pool authority and its stored bump. -/
@[inline] def matchesPda (work : Ptr) (n : UInt64) (program : Ptr) (pool : AccountView) : SolanaM Bool := do
  if (← tryFindProgramAddress work n program (work+192) (work+224)) != 0 then return false
  if (← loadU8 work 224) != (← readDataU8 pool 89) then return false
  pubkeyEq (work+192) (keyPtr pool)

@[inline] def validatePoolPda (pool : AccountView) (program : Ptr) : SolanaM Unit := do
  let w ← stackAlloc 232
  let p := dataPtr pool
  let len ← dataLen pool
  storeU64 w 176 0x656764656c627573
  storeU64 w 184 0x6c6f6f705f72
  seed w 0 (w+176) 14
  seed w 16 (p+8) 32
  seed w 32 (p+40) 8
  if len <= 192 then
    if ← matchesPda w 3 program pool then return ()
    SolanaM.require (len == 192) Err.invalidSeeds
  seed w 48 (p+96) 32
  seed w 64 (p+128) 32
  if len <= 216 then
    SolanaM.require (← matchesPda w 5 program pool) Err.invalidSeeds
    return ()
  seed w 80 (p+208) 32
  if len == 240 then
    if ← matchesPda w 6 program pool then return ()
  seed w 96 (p+88) 1
  seed w 112 (p+90) 1
  if len == 240 then
    SolanaM.require (← matchesPda w 8 program pool) Err.invalidSeeds
    return ()
  seed w 128 (p+248) 8
  if len == 256 then
    SolanaM.require (← matchesPda w 9 program pool) Err.invalidSeeds
    return ()
  seed w 144 (p+256) 8
  if len == 264 then
    SolanaM.require (← matchesPda w 10 program pool) Err.invalidSeeds
    return ()
  seed w 160 (p+264) 8
  SolanaM.require (← matchesPda w 11 program pool) Err.invalidSeeds

@[inline] def assertPrincipal (input : Ptr) : SolanaM Unit := do
  let (p, ix, program) ← Input.parse1 input
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  SolanaM.require (tag == 10 || tag == 11) Err.invalidInstructionData
  poolHeader p program
  validatePoolPda p program
  let principal ← readDataU64 p 80
  let policy ← readDataU8 p 88
  if tag == 10 then
    check (principal == 0)
    if policy == 0 && (← dataLen p) >= 208 then
      check ((← readDataU64 p 192) == 0 && (← readDataU64 p 200) == 0)
  else
    check (principal != 0 && policy == 0)
    if (← dataLen p) >= 208 then
      check ((← readDataU64 p 192) != 0 || (← readDataU64 p 200) != 0)

@[inline] def setVoteLock (input : Ptr) : SolanaM Unit := do
  let (auth,p,pos,ownerSlot,ix,program) ← Input.parse4 input
  SolanaM.require (ix.len == 2) Err.invalidInstructionData
  let locked ← loadU8 ix.ptr 1
  SolanaM.require ((← loadU8 ix.ptr 0) == 6 && locked <= 1) Err.invalidInstructionData
  AccountView.requireNonDup auth
  AccountView.requireNonDup pos
  let owner ← AccountView.resolveDup ownerSlot 0 auth
  SolanaM.require ((← isSigner auth) && (← isSigner owner)) Err.missingRequiredSignature
  poolHeader p program
  SolanaM.require (← pubkeyEq (ownerPtr pos) program) Err.illegalOwner
  check (← isWritable pos)
  check ((← dataLen p) >= 192)
  check (← nonzero (dataPtr p+160))
  same (dataPtr p+160) (keyPtr auth)
  let size ← dataLen pos
  check (size == 96 || size == 104 || size >= 120)
  check ((← readDataU64 pos 0) == 0x3130534f50425553)
  same (dataPtr pos+8) (keyPtr p)
  same (dataPtr pos+40) (keyPtr owner)
  let withdrawn ← readDataU8 pos 88
  check (withdrawn <= 1)
  if size == 96 then
    -- Historical position serialization clears all seven padding bytes.
    -- This format cannot persist a vote lock.
    writeDataU32 pos 89 0
    writeDataU32 pos 92 0
  else
    check ((← readDataU8 pos 97) <= 1)
    if size == 104 then
      writeDataU32 pos 98 0
      writeDataU32 pos 100 0
    else
      let terminal ← readDataU8 pos 98
      check (terminal <= 1)
      if terminal == 1 then
        check (withdrawn == 1 && (← readDataU64 pos 72) == 0)
    writeDataU8 pos 97 locked

def dispatch (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 1 then assertPrincipal input
  else
    SolanaM.require (n >= 4) Err.invalidInstructionData
    setVoteLock input

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end DecisionGov.SubledgerProgram
