import DecisionGov.Adapter

/-! TWAP configuration and book instructions from d1a147c.
    A Squads vault PDA must sign every call. The auction and settlement
    instructions are a separate part of the Rust program. -/
set_option autoImplicit false
namespace DecisionGov.TwapProgram
open LeanSVM LeanSVM.AccountView
open Adapter (check seed same)

@[inline] def requireSquadsVault (vault config : AccountView) : SolanaM Unit := do
  SolanaM.require (← isSigner vault) Err.missingRequiredSignature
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

@[inline] def header (vault config : AccountView) (program : Ptr) : SolanaM Unit := do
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

def dispatch (input : Ptr) : SolanaM Unit := do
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
