import DecisionGov.Adapter
import LeanSVM.CPI

/-! TWAP configuration, book setters and pool custody from d1a147c.
    The first transfer and every setter require Squads. A live owner exit
    can return the roles to the bound pool and permit a public re-handoff. -/
set_option autoImplicit false
namespace DecisionGov.TwapProgram
open LeanSVM LeanSVM.AccountView
open Adapter (check seed same)

@[inline] def requireSquadsVault (vault config : AccountView) : SolanaM Unit := do
  let w ← stackAlloc 176
  storeU64 w 120 0x67697369746c756d
  storeU64 w 128 0x746c756176
  storeU64 w 136 0
  -- SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf
  storeU64 w 144 0x6823e247cec48106
  storeU64 w 152 0x09af87c85e55b1b8
  storeU64 w 160 0xf5a36cb6fb7efc2e
  storeU64 w 168 0xa8b79cacd468bf2f
  seed w 0 (w+120) 8
  seed w 16 (dataPtr config+104) 32
  seed w 32 (w+128) 5
  seed w 48 (w+136) 1
  Adapter.requirePda w 4 (w+144) (keyPtr vault)

@[inline] def remainderAt (len : UInt64) : UInt64 :=
  if len == 232 then 225 else if len == 264 then 257 else 267

@[inline] def readRemainders (p : Ptr) : SolanaM UInt64 := do
  return (← loadU32 p 0).toUInt64 ||| ((← loadU8 p 4).toUInt64 <<< 32)

@[noinline] def identity (vault config : AccountView) (program : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vault
  AccountView.requireNonDup config
  SolanaM.require (← pubkeyEq (ownerPtr config) program) Err.illegalOwner
  let len ← dataLen config
  check (len == 232 || len == 264 || len >= 272)
  check ((← readDataU64 config 0) == 0x3147464350415754)
  if len >= 272 then
    check ((← readDataU8 config 265) <= 2 && (← readDataU8 config 266) <= 1)
  check ((← readRemainders (dataPtr config + remainderAt len)) < 1000000000000)
  requireSquadsVault vault config

@[inline] def header (vault config : AccountView) (program : Ptr) : SolanaM Unit := do
  identity vault config program
  SolanaM.require (← isSigner vault) Err.missingRequiredSignature

@[inline] def reconfigure (c : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 3) Err.invalidInstructionData
  let bps ← loadU16 ix.ptr 1
  let savings ← loadU16 (dataPtr c) 189
  SolanaM.require (bps.toUInt64 + savings.toUInt64 <= 10000) Err.invalidInstructionData
  let packed := dataPtr c + remainderAt (← dataLen c)
  let lower := (← readRemainders packed) % 100000000
  storeU32 packed 0 lower.toUInt32
  storeU8 packed 4 0
  storeU16 (dataPtr c) 168 bps

/-- The two limbs of the floor are unsigned and serialized little-endian. -/
@[inline] def setReservedFloor (c : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 17) Err.invalidInstructionData
  let lo ← loadU64 ix.ptr 1
  let hi ← loadU64 ix.ptr 9
  let prevLo ← readDataU64 c 173
  let prevHi ← readDataU64 c 181
  if prevLo != 0xffffffffffffffff || prevHi != 0xffffffffffffffff then
    SolanaM.require (hi > prevHi || (hi == prevHi && lo >= prevLo)) Err.invalidArgument
    SolanaM.require (hi != 0xffffffffffffffff || lo != 0xffffffffffffffff) Err.invalidArgument
  writeDataU64 c 173 lo
  writeDataU64 c 181 hi

@[inline] def changeConfig (vault c : AccountView) (ix : ByteSlice) (program : Ptr) : SolanaM Unit := do
  header vault c program
  check (← isWritable c)
  let tag ← loadU8 ix.ptr 0
  if tag == 2 then reconfigure c ix
  else
    SolanaM.require (tag == 4) Err.invalidInstructionData
    setReservedFloor c ix
  -- The old serializers cleared the two trailing padding bytes.
  if (← dataLen c) == 232 then storeU16 (dataPtr c) 230 0
  if (← dataLen c) == 264 then storeU16 (dataPtr c) 262 0

@[inline] def changeBook (vault c b : AccountView) (ix : ByteSlice) (program : Ptr) : SolanaM Unit := do
  header vault c program
  AccountView.requireNonDup b
  SolanaM.require (← pubkeyEq (ownerPtr b) program) Err.illegalOwner
  check (← isWritable b)
  check ((← dataLen b) >= 5996)
  check ((← readDataU64 b 0) == 0x314b4f4250415754)
  same (dataPtr b + 8) (keyPtr c)
  let tag ← loadU8 ix.ptr 0
  if tag == 6 then
    SolanaM.require (ix.len == 33) Err.invalidInstructionData
    let denLo ← loadU64 ix.ptr 17
    let denHi ← loadU64 ix.ptr 25
    SolanaM.require (denLo != 0 || denHi != 0) Err.invalidInstructionData
    writeDataU64 b 200 (← loadU64 ix.ptr 1)
    writeDataU64 b 208 (← loadU64 ix.ptr 9)
    writeDataU64 b 216 denLo
    writeDataU64 b 224 denHi
  else
    SolanaM.require (tag == 12 && ix.len == 9) Err.invalidInstructionData
    let fee ← loadU64 ix.ptr 1
    SolanaM.require (fee <= (← readDataU64 b 284)) Err.invalidInstructionData
    writeDataU64 b 284 fee

@[noinline] def subledger (p : Ptr) : SolanaM Unit := do
  -- Sub1edger1111111111111111111111111111111111
  check ((← loadU64 p 0) == 0x45936104d8faa206)
  check ((← loadU64 p 8) == 0x10391c23d5b9d354)
  check ((← loadU64 p 16) == 0xaa10b7d1f35a42eb)
  check ((← loadU64 p 24) == 0xdc2e1eed)

@[noinline] def boundMarket (c market engine : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup market
  AccountView.requireNonDup engine
  same (dataPtr c + 40) (keyPtr market)
  same (dataPtr c + 72) (keyPtr engine)
  same (ownerPtr market) (keyPtr engine)
  check (← isExecutable engine)
  check ((← dataLen market) == 2987)
  check ((← readDataU64 market 0) == 0x5045524356313600)
  check ((← loadU16 (dataPtr market) 8) == 16 && (← readDataU8 market 10) == 1)

@[noinline] def lifecycle (vault market engine : AccountView) : SolanaM Unit := do
  let current := dataPtr market + 16
  if ← pubkeyEq current (keyPtr vault) then return ()
  let w ← stackAlloc 176
  -- market-controller, Squads vault, market, Percolator
  storeU64 w 120 0x632d74656b72616d
  storeU64 w 128 0x656c6c6f72746e6f
  storeU64 w 136 0x72
  storeU64 w 144 0x026242a3ec53342b
  storeU64 w 152 0xca438108d8f64c3d
  storeU64 w 160 0x1363e6423604004c
  storeU64 w 168 0xfa00ec1ce72ccdf2
  seed w 0 (w+120) 17
  seed w 16 (keyPtr vault) 32
  seed w 32 (keyPtr market) 32
  seed w 48 (keyPtr engine) 32
  Adapter.requirePda w 4 (w+144) current

/-- Preserve DAO buffers. The previous pool contribution is replaced only
    on a current-layout re-handoff. Subtract and add with checked u128 limbs. -/
@[noinline] def importFloor (c pool vault : AccountView) (principal : UInt64) : SolanaM Unit := do
  let n ← dataLen c
  check (n >= 264)
  check (← isWritable c)
  let old := dataPtr c + 225
  let bound ← pubkeyEq old (keyPtr pool)
  if !bound then
    check (((← loadU64 old 0) ||| (← loadU64 old 8) ||| (← loadU64 old 16) ||| (← loadU64 old 24)) == 0)
  if !(← isSigner vault) then
    check (bound && n >= 272)
    check ((← readDataU8 c 265) == 1 && (← readDataU8 c 266) == 1)
  let lo ← readDataU64 c 173
  let hi ← readDataU64 c 181
  let unset := lo == 0xffffffffffffffff && hi == 0xffffffffffffffff
  if bound && n >= 272 then
    let prior ← readDataU64 c 257
    check (!unset && (hi != 0 || lo >= prior))
    let keep := lo - prior
    let upper := if lo < prior then hi - 1 else hi
    let low := keep + principal
    let high := if low < keep then upper + 1 else upper
    check (high >= upper)
    writeDataU64 c 173 low
    writeDataU64 c 181 high
  else if unset || (hi == 0 && lo < principal) then
    writeDataU64 c 173 principal
    writeDataU64 c 181 0
  pubkeyCopy old (keyPtr pool)
  if n >= 272 then
    writeDataU64 c 257 principal
    writeDataU8 c 265 1
    writeDataU8 c 266 0
  else
    storeU16 (dataPtr c) 262 0

/-- Scratch for ten account metas and infos, up to 36 argument bytes, then
    three seeds, a signer, seed text and the derived authority. -/
@[inline] def signer (w : Ptr) (c auth : AccountView) (program : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup auth
  storeU64 w 864 0x302d74656b72616d
  storeU64 w 872 0x706177742d
  seed w 800 (w+864) 13
  seed w 816 (keyPtr c) 32
  seed w 832 (dataPtr c+172) 1
  seed w 848 (w+800) 3
  check ((← createProgramAddress (w+800) 3 program (w+880)) == 0)
  same (w+880) (keyPtr auth)

@[inline] def info (w i : Ptr) (a : AccountView) (write sign : UInt8) : SolanaM Unit := do
  CPI.writeMeta (w+40+i*16) a write sign
  CPI.writeAccountInfo (w+200+i*56) a

@[inline] def grant (w : Ptr) (kind : UInt8) : SolanaM Unit := do
  storeU8 w 763 kind
  let status ← sysInvokeSignedC w (w+200) 3 (w+848) 1
  SolanaM.require (status == 0) status

@[noinline] def accept (input : Ptr) : SolanaM Unit := do
  let (vault,pool,c,auth,market,engine,ix,program) ← Input.parse6 input
  check (ix.len == 17)
  check ((← loadU8 ix.ptr 0) == 15 && (← loadU64 ix.ptr 9) == 0)
  AccountView.requireNonDup pool
  AccountView.requireSigner pool
  subledger (ownerPtr pool)
  identity vault c program
  boundMarket c market engine
  lifecycle vault market engine
  let w ← stackAlloc 912
  signer w c auth program
  info w 0 pool 0 1
  info w 1 auth 0 1
  info w 2 market 1 0
  storeU32 w 760 65
  pubkeyCopy (w+764) (keyPtr auth)
  CPI.writeInstruction w (keyPtr engine) (w+40) 3 (w+760) 36
  importFloor c pool vault (← loadU64 ix.ptr 1)
  grant w 2
  grant w 1
  grant w 0

@[inline] def returnRoles (w : Ptr) (auth pool market engine sub : AccountView) : SolanaM Unit := do
  info w 0 auth 0 1
  info w 1 pool 0 0
  info w 2 market 1 0
  info w 3 engine 0 0
  storeU8 w 760 7
  CPI.writeInstruction w (keyPtr sub) (w+40) 4 (w+760) 1
  let status ← sysInvokeSignedC w (w+200) 4 (w+848) 1
  SolanaM.require (status == 0) status

/-- A live owner return includes the full witnessed exit. A failed second
    CPI rolls back all three rotations. Resolved public recovery is separate. -/
@[noinline] def recover (input : Ptr) : SolanaM Unit := do
  let (vault,c,auth,pool,market,engine,sub,ix,program) ← Input.parse7 input
  check (ix.len > 0)
  check ((← loadU8 ix.ptr 0) == 16)
  AccountView.requireNonDup pool
  AccountView.requireNonDup sub
  check (← isExecutable sub)
  subledger (keyPtr sub)
  identity vault c program
  boundMarket c market engine
  check ((← dataLen c) >= 264)
  same (dataPtr c+225) (keyPtr pool)
  let w ← stackAlloc 912
  signer w c auth program
  if ← isSigner vault then
    check ((← Input.numAccounts input) == 7 && ix.len == 1)
    return ← returnRoles w auth pool market engine sub
  check ((← Input.numAccounts input) == 14 && ix.len == 17)
  check ((← readDataU8 market 1058) == 0)
  check ((← dataLen c) >= 272)
  check ((← readDataU8 c 265) == 1 && (← readDataU8 c 266) == 0)
  AccountView.requireWritable c
  AccountView.requireWritable pool
  let owner ← nextCursor sub
  let pos ← nextCursor owner
  let dst ← nextCursor pos
  let holding ← nextCursor dst
  let funds ← nextCursor holding
  let va ← nextCursor funds
  let tok ← nextCursor va
  AccountView.requireNonDup owner
  AccountView.requireNonDup pos
  AccountView.requireNonDup dst
  AccountView.requireNonDup holding
  AccountView.requireNonDup funds
  AccountView.requireNonDup va
  AccountView.requireNonDup tok
  AccountView.requireSigner owner
  AccountView.requireWritable pos
  AccountView.requireWritable dst
  AccountView.requireWritable holding
  AccountView.requireWritable funds
  CPI.checkTokenProg tok
  returnRoles w auth pool market engine sub
  info w 0 owner 0 1
  info w 1 pool 1 0
  info w 2 pos 1 0
  info w 3 dst 1 0
  info w 4 holding 1 0
  info w 5 market 1 0
  info w 6 funds 1 0
  info w 7 va 0 0
  info w 8 engine 0 0
  info w 9 tok 0 0
  storeU8 w 760 13
  storeU64 w 761 (← loadU64 ix.ptr 1)
  storeU64 w 769 (← loadU64 ix.ptr 9)
  CPI.writeInstruction w (keyPtr sub) (w+40) 10 (w+760) 17
  let status ← sysInvokeSignedC w (w+200) 10 0 0
  SolanaM.require (status == 0) status
  writeDataU8 c 266 1

def dispatch (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 6 then return ← accept input
  if n == 7 || n == 14 then return ← recover input
  if (← Input.numAccounts input) == 2 then
    let (vault,c,ix,program) ← Input.parse2 input
    SolanaM.require (ix.len > 0) Err.invalidInstructionData
    changeConfig vault c ix program
  else
    let (vault,c,b,ix,program) ← Input.parse3 input
    SolanaM.require (ix.len > 0) Err.invalidInstructionData
    let tag ← loadU8 ix.ptr 0
    if tag == 2 || tag == 4 then changeConfig vault c ix program
    else changeBook vault c b ix program

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end DecisionGov.TwapProgram
