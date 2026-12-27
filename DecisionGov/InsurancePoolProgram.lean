import DecisionGov.SubledgerProgram
import LeanSVM.CPI

/-! Asset-0 insurance instructions for the pinned Rust v16 layout.
    This profile checks the at-par, balanced, unencumbered case before
    specializing the share and domain calculations. -/
set_option autoImplicit false
namespace DecisionGov.InsurancePoolProgram
open LeanSVM LeanSVM.AccountView
open Adapter (check same seed)

@[noinline] def engineKey (engine : AccountView) : SolanaM Unit := do
  let p := keyPtr engine
  check (← isExecutable engine)
  check ((← loadU64 p 0) == 0xfad04ed9c394cd05)
  check ((← loadU64 p 8) == 0x68d93077743aba0b)
  check ((← loadU64 p 16) == 0x9b4cb642cc94d8b6)
  check ((← loadU64 p 24) == 0x9ae70fdb)

/-- The CPI scratch contains an instruction, six metas, six account infos,
    24 argument bytes, twelve pool seeds and a single signer descriptor.
    The last 56 bytes hold the prefix, derived key and canonical bump. -/
@[inline] def preparePool (w : Ptr) (pool : AccountView) (program : Ptr) : SolanaM Unit := do
  let p := dataPtr pool
  let seeds := w+496
  storeU64 w 704 0x656764656c627573
  storeU64 w 712 0x6c6f6f705f72
  seed seeds 0 (w+704) 14
  seed seeds 16 (p+8) 32
  seed seeds 32 (p+40) 8
  seed seeds 48 (p+96) 32
  seed seeds 64 (p+128) 32
  seed seeds 80 (p+208) 32
  seed seeds 96 (p+88) 1
  seed seeds 112 (p+90) 1
  seed seeds 128 (p+248) 8
  seed seeds 144 (p+256) 8
  seed seeds 160 (p+264) 8
  check ((← tryFindProgramAddress seeds 11 program (w+720) (w+752)) == 0)
  same (w+720) (keyPtr pool)
  check ((← readDataU8 pool 89) == (← loadU8 w 752))
  seed seeds 176 (w+752) 1
  seed w 688 seeds 12

@[inline] def info (w i : Ptr) (a : AccountView) (write sign : UInt8) : SolanaM Unit := do
  CPI.writeMeta (w+40+i*16) a write sign
  CPI.writeAccountInfo (w+136+i*56) a

@[noinline] def rentFloor (size : UInt64) : SolanaM UInt64 := do
  let r ← stackAlloc 24
  SolanaM.require ((← getRent r) == 0) Err.unsupportedSysvar
  let rate ← loadU64 r 0
  let bits ← loadU64 r 8
  -- Support the current 1.0 threshold and the historical 2.0 exactly.
  check (bits == 0x3ff0000000000000 || bits == 0x4000000000000000)
  check (size <= 272 && rate > 0 && rate <= 0xffffffff)
  let base := rate * (size + 128)
  return if bits == 0x4000000000000000 then base * 2 else base

@[inline] def createPda (owner pos sys : AccountView) (program signer size : Ptr) : SolanaM Unit := do
  CPI.checkSystemProg sys
  same (ownerPtr pos) (keyPtr sys)
  check ((← dataLen pos) == 0)
  let available ← lamports pos
  let required ← rentFloor size
  if available < required then
    CPI.systemTransfer sys owner pos (required - available)
  let buf ← stackAlloc 152
  let accounts := buf+56
  let args := buf+112
  CPI.writeMeta (buf+40) pos 1 1
  CPI.writeAccountInfo accounts pos
  storeU32 args 0 8
  storeU64 args 4 size
  CPI.writeInstruction buf (keyPtr sys) (buf+40) 1 args 12
  let allocate ← sysInvokeSignedC buf accounts 1 signer 1
  SolanaM.require (allocate == 0) allocate
  check ((← dataLen pos) == size)
  CPI.writeAccountInfo accounts pos
  storeU32 args 0 1
  pubkeyCopy (args+4) program
  CPI.writeInstruction buf (keyPtr sys) (buf+40) 1 args 36
  let assign ← sysInvokeSignedC buf accounts 1 signer 1
  SolanaM.require (assign == 0) assign
  same (ownerPtr pos) program

@[noinline] def positionPda (owner pool pos sys : AccountView) (program : Ptr) : SolanaM Unit := do
  let w ← stackAlloc 152
  storeU64 w 0 0x656764656c627573
  storeU64 w 8 0x697469736f705f72
  storeU64 w 16 0x6e6f
  seed w 24 w 18
  seed w 40 (keyPtr pool) 32
  seed w 56 (keyPtr owner) 32
  check ((← tryFindProgramAddress (w+24) 3 program (w+104) (w+136)) == 0)
  same (w+104) (keyPtr pos)
  if (← dataLen pos) == 0 then
    -- Only deposits supply the system program in the final slot.
    seed w 72 (w+136) 1
    seed w 88 (w+24) 4
    createPda owner pos sys program (w+88) 120
    writeDataU64 pos 0 0x3130534f50425553
    pubkeyCopy (dataPtr pos+8) (keyPtr pool)
    pubkeyCopy (dataPtr pos+40) (keyPtr owner)
  same (ownerPtr pos) program
  check ((← dataLen pos) == 120)
  check ((← readDataU64 pos 0) == 0x3130534f50425553)
  same (dataPtr pos+8) (keyPtr pool)
  same (dataPtr pos+40) (keyPtr owner)
  check ((← readDataU8 pos 88) == 0 && (← readDataU8 pos 97) <= 1)
  check ((← readDataU32 pos 98) == 0 && (← readDataU8 pos 102) == 0 && (← readDataU8 pos 103) == 0)

@[noinline] def vaultPda (market auth engine : AccountView) : SolanaM Unit := do
  let w ← stackAlloc 120
  storeU64 w 40 0x746c756176
  seed w 0 (w+40) 5
  seed w 16 (keyPtr market) 32
  Adapter.requirePda w 2 (keyPtr engine) (keyPtr auth)

/-- At par the virtual offset cancels exactly. The low word wraps modulo
    2^64. The carry comes from multiplying two 32-bit limbs by 1,000,000. -/
@[inline] def shareHi (x : UInt64) : UInt64 :=
  let carry : UInt64 := ((x &&& 0xffffffff) * (1000000 : UInt64)) >>> 32
  let high : UInt64 := (x >>> 32) * (1000000 : UInt64)
  (high + carry) >>> 32

@[noinline] def checkShares (p : Ptr) (x : UInt64) : SolanaM Unit := do
  check ((← loadU64 p 0) == x * 1000000 && (← loadU64 p 8) == shareHi x)

@[noinline] def recordShares (p : Ptr) (x : UInt64) : SolanaM Unit := do
  storeU64 p 0 (x * 1000000)
  storeU64 p 8 (shareHi x)

@[noinline] def word128 (p : Ptr) (x : UInt64) : SolanaM Unit := do
  check ((← loadU64 p 0) == x && (← loadU64 p 8) == 0)

@[noinline] def empty128Bytes (p : Ptr) : SolanaM Unit := do
  word128 p 0
  word128 (p+16) 0
  word128 (p+32) 0
  word128 (p+48) 0
  word128 (p+64) 0
  word128 (p+80) 0
  word128 (p+96) 0
  word128 (p+112) 0

/-- One live asset, no open positions or pending losses. An unsupported
    state fails before spending. The same checks also run after every CPI chain. -/
@[noinline] def healthy (market pool : AccountView) (total : UInt64) : SolanaM Unit := do
  check ((← dataLen market) == 2987)
  let m := dataPtr market
  check ((← loadU64 m 0) == 0x5045524356313600)
  check ((← loadU32 m 8) == 0x10010)
  same (m+48) (dataPtr pool+8)
  same (m+464) (keyPtr market)
  check ((← loadU32 m 498) == 1 && (← loadU32 m 745) == 1)
  check ((← loadU8 m 1058) == 0)
  same (m+1214) (keyPtr pool)
  same (m+1246) (keyPtr pool)
  word128 (m+765) total
  word128 (m+909) 0
  word128 (m+925) total
  word128 (m+2201) (total / 2)
  word128 (m+2217) (total - total / 2)
  word128 (m+2233) 0
  word128 (m+2249) 0
  word128 (m+2843) 0
  word128 (m+2915) 0
  -- Asset-0 open interest, position counts, loss accumulators, modes and barriers.
  empty128Bytes (m+1911)
  empty128Bytes (m+2055)
  check ((← loadU8 m 2199) == 0 && (← loadU8 m 2200) == 0)
  word128 (m+2265) 0

@[noinline] def token (acc tok pool : AccountView) (authority : Ptr) : SolanaM Unit := do
  same (ownerPtr acc) (keyPtr tok)
  check ((← dataLen acc) == 165 && (← readDataU8 acc 108) == 1)
  same (dataPtr acc) (dataPtr pool+8)
  same (dataPtr acc+32) authority

@[inline] def transfer (w : Ptr) (src dst authority tok : AccountView) (amount : UInt64)
    (signed : Bool) : SolanaM Unit := do
  info w 0 src 1 0
  info w 1 dst 1 0
  info w 2 authority 0 1
  storeU8 w 472 3
  storeU64 w 473 amount
  CPI.writeInstruction w (keyPtr tok) (w+40) 3 (w+472) 9
  let rc ← sysInvokeSignedC w (w+136) 3 (if signed then w+688 else 0) (if signed then 1 else 0)
  SolanaM.require (rc == 0) rc

@[inline] def prepareEngine (w : Ptr) (pool market holding vault : AccountView) : SolanaM Unit := do
  info w 0 pool 0 1
  info w 1 market 1 0
  info w 2 holding 1 0
  info w 3 vault 1 0

@[inline] def engineCall (w : Ptr) (engine : AccountView) (tag domain : UInt8) (amount : UInt64) : SolanaM Unit := do
  storeU8 w 472 tag
  storeU8 w 473 domain
  storeU8 w 474 0
  storeU64 w 475 amount
  storeU64 w 483 0
  let count : UInt64 := if tag == 56 then 5 else 6
  CPI.writeInstruction w (keyPtr engine) (w+40) count (w+472) 19
  let rc ← sysInvokeSignedC w (w+136) count (w+688) 1
  SolanaM.require (rc == 0) rc

@[noinline] def flow (input : Ptr) : SolanaM Unit := do
  check ((← Input.numAccounts input) == 10)
  let owner := Input.firstAccount input
  let pool ← nextCursor owner
  let pos ← nextCursor pool
  let wallet ← nextCursor pos
  let holding ← nextCursor wallet
  let market ← nextCursor holding
  let vault ← nextCursor market
  let a7 ← nextCursor vault
  let a8 ← nextCursor a7
  let a9 ← nextCursor a8
  let tailPtr ← nextCursor a9
  AccountView.requireNonDup owner
  AccountView.requireNonDup pool
  AccountView.requireNonDup pos
  AccountView.requireNonDup wallet
  AccountView.requireNonDup holding
  AccountView.requireNonDup market
  AccountView.requireNonDup vault
  AccountView.requireNonDup a7
  AccountView.requireNonDup a8
  AccountView.requireNonDup a9
  AccountView.requireSigner owner
  AccountView.requireWritable pool
  AccountView.requireWritable pos
  AccountView.requireWritable market
  AccountView.requireWritable wallet
  AccountView.requireWritable holding
  AccountView.requireWritable vault
  let n ← rawLoadU64 tailPtr
  check (n == 9 || n == 17)
  let ix := tailPtr + 8
  let program := ix + n
  let tag ← loadU8 ix 0
  let deposit := tag == 4
  check (((deposit || tag == 5) && n == 9) || (tag == 13 && n == 17))
  let qty ← loadU64 ix 1
  check (qty != 0 && qty <= 10000000000000000)
  let engine := if deposit then a7 else a8
  let tok := if deposit then a8 else a9
  CPI.checkTokenProg tok
  engineKey engine
  same (ownerPtr market) (keyPtr engine)
  same (ownerPtr pool) program
  check ((← dataLen pool) == 272)
  check ((← readDataU64 pool 0) == 0x314c4f4f50425553 && (← readDataU64 pool 40) == 0)
  check ((← readDataU8 pool 88) == 0 && (← readDataU8 pool 90) == 0)
  check ((← readDataU32 pool 91) == 0 && (← readDataU8 pool 95) == 0)
  same (dataPtr pool+48) (keyPtr vault)
  same (dataPtr pool+96) (keyPtr market)
  same (dataPtr pool+128) (keyPtr engine)
  let w ← stackAlloc 760
  preparePool w pool program
  let total ← readDataU64 pool 80
  check (total <= 10000000000000000)
  checkShares (dataPtr pool+192) total
  healthy market pool total
  token wallet tok pool (keyPtr owner)
  token holding tok pool (keyPtr pool)
  same (ownerPtr vault) (keyPtr tok)
  check ((← dataLen vault) == 165)
  same (dataPtr vault) (dataPtr pool+8)
  let now ← getClockSlot
  if deposit then
    CPI.checkSystemProg a9
    check (now >= (← readDataU64 pool 256) && now < (← readDataU64 pool 240))
    check (total + qty <= 10000000000000000)
  else
    vaultPda market a7 engine
    check ((← dataLen pos) == 120)
  positionPda owner pool pos a9 program
  let principal ← readDataU64 pos 72
  check (principal <= total)
  checkShares (dataPtr pos+104) principal
  let before ← readDataU64 wallet 64
  let transient ← readDataU64 holding 64
  let funds ← readDataU64 vault 64
  if !deposit then
    check (qty <= principal && (← readDataU8 pos 97) == 0)
    if tag == 13 then
      check (qty == principal && (← loadU64 ix 9) == (← readDataU64 pos 89))
  let nextTotal := if deposit then total + qty else total - qty
  let nextPrincipal := if deposit then principal + qty else principal - qty
  let oldLong := total / 2
  let newLong := nextTotal / 2
  if deposit then
    transfer w wallet holding owner tok qty false
    prepareEngine w pool market holding vault
    info w 4 tok 0 0
    let credit := newLong - oldLong
    if credit != 0 then engineCall w engine 56 0 credit
    if qty != credit then engineCall w engine 56 1 (qty - credit)
    check (before >= qty && (← readDataU64 wallet 64) == before - qty)
    check ((← readDataU64 vault 64) == funds + qty)
    writeDataU64 pos 89 now
  else
    -- Withdrawal consumes long first. To debit short we withdraw through
    -- the required short atom and return the remaining long budget.
    let restore := if oldLong - newLong == qty then 0 else newLong
    prepareEngine w pool market holding vault
    info w 4 a7 0 0
    info w 5 tok 0 0
    engineCall w engine 57 0 (qty + restore)
    if restore != 0 then
      info w 4 tok 0 0
      engineCall w engine 56 0 restore
    transfer w holding wallet pool tok qty true
    check ((← readDataU64 wallet 64) == before + qty)
    check (funds >= qty && (← readDataU64 vault 64) == funds - qty)
    let prior ← readDataU64 pos 80
    let sum := prior + qty
    writeDataU64 pos 80 (if sum < prior then 0xffffffffffffffff else sum)
    if nextPrincipal == 0 then writeDataU8 pos 88 1
  check ((← readDataU64 holding 64) == transient)
  healthy market pool nextTotal
  writeDataU64 pool 80 nextTotal
  writeDataU64 pos 72 nextPrincipal
  recordShares (dataPtr pool+192) nextTotal
  recordShares (dataPtr pos+104) nextPrincipal

end DecisionGov.InsurancePoolProgram
