import DecisionGov.InsurancePoolProgram

/-! TWAP configuration, book setters and pool custody from d1a147c.
    The first transfer and every setter require Squads. A live owner exit
    can return the roles to the bound pool and permit a public re-handoff. -/
set_option autoImplicit false
namespace DecisionGov.TwapProgram
open LeanSVM LeanSVM.AccountView
open Adapter (check seed same)

/-- The runtime represents a repeated account by the index of its first slot.
    Resolve that index before reading a key, owner or data, including when
    the payer also serves as the named governance authority. -/
@[noinline] def accountAt (input slot : Ptr) (index : UInt64) : SolanaM AccountView := do
  let d ← loadU8 slot 0
  if d == ABI.nonDupMarker then return slot
  check (d.toUInt64 < index)
  let first ← Input.skipAccounts (Input.firstAccount input) d.toUInt64
  AccountView.requireNonDup first
  return first

@[inline] def nonzeroKey (k : Ptr) : SolanaM Unit := do
  check (((← loadU64 k 0) ||| (← loadU64 k 8) ||| (← loadU64 k 16) ||| (← loadU64 k 24)) != 0)

/-- The Borsh optional rent collector shifts the count and member by 32 bytes.
    The sole member and the configuration authority must both name the DAO. -/
@[noinline] def validateControl (ms dao : AccountView) : SolanaM Unit := do
  let owner := ownerPtr ms
  SolanaM.require ((← loadU64 owner 0) == 0x6823e247cec48106 &&
    (← loadU64 owner 8) == 0x09af87c85e55b1b8 && (← loadU64 owner 16) == 0xf5a36cb6fb7efc2e &&
    (← loadU64 owner 24) == 0xa8b79cacd468bf2f) Err.illegalOwner
  nonzeroKey (keyPtr dao)
  let n ← dataLen ms
  check (n >= 133)
  check ((← readDataU64 ms 0) == 0xec4fa144ba7974e0)
  same (dataPtr ms + 40) (keyPtr dao)
  check ((← loadU16 (dataPtr ms) 72) == 1)
  check ((← readDataU32 ms 74) >= 604800)
  let collector ← readDataU8 ms 94
  check (collector <= 1)
  let shift := collector.toUInt64 * 32
  check (n >= 133 + shift)
  let tail := dataPtr ms + shift
  check ((← loadU32 tail 96) == 1)
  same (tail+100) (keyPtr dao)
  check ((← loadU8 tail 132) == 7)

@[inline] def authoritySeeds (w text : Ptr) (c : AccountView) : SolanaM Unit := do
  -- market-0-twap
  storeU64 text 0 0x302d74656b72616d
  storeU64 text 8 0x706177742d
  seed w 0 text 13
  seed w 16 (keyPtr c) 32

/-- TWAP InitConfig, tag 0. No signer is required from the DAO at creation.
    The floor stays at u128::MAX until the separate handoff or floor setter. -/
@[noinline] def initConfig (input : Ptr) : SolanaM Unit := do
  let (payer,coinSlot,marketSlot,cSlot,msSlot,daoSlot,engineSlot,sysSlot,ix,program) ← Input.parse8 input
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  SolanaM.require ((← loadU8 ix.ptr 0) == 0) Err.invalidInstructionData
  AccountView.requireNonDup payer
  AccountView.requireSigner payer
  let coin ← accountAt input coinSlot 1
  let market ← accountAt input marketSlot 2
  let c ← accountAt input cSlot 3
  let ms ← accountAt input msSlot 4
  let dao ← accountAt input daoSlot 5
  let engine ← accountAt input engineSlot 6
  let sys ← accountAt input sysSlot 7
  CPI.checkSystemProg sys
  validateControl ms dao
  nonzeroKey (keyPtr engine)
  -- Six config seeds including the bump, signer descriptor, seed literal,
  -- output address and bump. Authority derivation uses a separate buffer.
  let w ← stackAlloc 264
  storeU64 w 112 0x6e6f635f70617774
  storeU64 w 120 0x676966
  seed w 0 (w+112) 11
  seed w 16 (keyPtr market) 32
  seed w 32 (keyPtr ms) 32
  seed w 48 (keyPtr coin) 32
  seed w 64 (keyPtr engine) 32
  SolanaM.require ((← tryFindProgramAddress w 5 program (w+128) (w+160)) == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq (w+128) (keyPtr c)) Err.invalidSeeds
  SolanaM.require ((← dataLen c) == 0) Err.accountAlreadyInitialized
  AccountView.requireWritable c
  authoritySeeds (w+168) (w+200) c
  SolanaM.require ((← tryFindProgramAddress (w+168) 2 program (w+216) (w+248)) == 0) Err.invalidSeeds
  seed w 80 (w+160) 1
  seed w 96 w 6
  InsurancePoolProgram.createPda payer c sys program (w+96) 272
  -- Allocate creates a zeroed buffer, including all carry and custody fields.
  let p := dataPtr c
  storeU64 p 0 0x3147464350415754
  pubkeyCopy (p+8) (keyPtr coin)
  pubkeyCopy (p+40) (keyPtr market)
  pubkeyCopy (p+72) (keyPtr engine)
  pubkeyCopy (p+104) (keyPtr ms)
  pubkeyCopy (p+136) (keyPtr dao)
  storeU16 p 168 8000
  storeU8 p 171 (← loadU8 w 160)
  storeU8 p 172 (← loadU8 w 248)
  storeU64 p 173 0xffffffffffffffff
  storeU64 p 181 0xffffffffffffffff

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

/-- The auction split uses a policy-dependent denominator. Changing that
    split preserves the two fixed-denominator carries in the lower digits. -/
@[inline] def resetSplit (c : AccountView) : SolanaM Unit := do
  let packed := dataPtr c + remainderAt (← dataLen c)
  let lower := (← readRemainders packed) % 100000000
  storeU32 packed 0 lower.toUInt32
  storeU8 packed 4 0

@[inline] def clearPadding (c : AccountView) : SolanaM Unit := do
  if (← dataLen c) == 232 then storeU16 (dataPtr c) 230 0
  if (← dataLen c) == 264 then storeU16 (dataPtr c) 262 0

@[inline] def reconfigure (c : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 3) Err.invalidInstructionData
  let bps ← loadU16 ix.ptr 1
  let savings ← loadU16 (dataPtr c) 189
  SolanaM.require (bps.toUInt64 + savings.toUInt64 <= 10000) Err.invalidInstructionData
  resetSplit c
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
  clearPadding c

/-- SPL Token's 165-byte Account. Book custody requires a valid delegate
    encoding. The two policy destinations additionally disallow delegation. -/
@[noinline] def tokenAccount (acc : AccountView) : SolanaM Unit := do
  let p := ownerPtr acc
  SolanaM.require ((← loadU64 p 0) == CPI.TOKEN_PROG_W0 &&
    (← loadU64 p 8) == CPI.TOKEN_PROG_W1 && (← loadU64 p 16) == CPI.TOKEN_PROG_W2 &&
    (← loadU64 p 24) == CPI.TOKEN_PROG_W3) Err.illegalOwner
  check ((← dataLen acc) == 165)
  check ((← readDataU32 acc 72) <= 1 && (← readDataU8 acc 108) == 1)
  check ((← readDataU32 acc 109) <= 1)
  check ((← readDataU32 acc 129) == 0)

@[noinline] def cleanToken (acc : AccountView) : SolanaM Unit := do
  tokenAccount acc
  check ((← readDataU32 acc 72) == 0 && (← readDataU64 acc 121) == 0)

@[noinline] def ownedByAuthority (acc c : AccountView) (program : Ptr) : SolanaM Unit := do
  let w ← stackAlloc 96
  authoritySeeds w (w+48) c
  seed w 32 (dataPtr c+172) 1
  SolanaM.require ((← createProgramAddress w 3 program (w+64)) == 0) Err.invalidSeeds
  same (dataPtr acc+32) (w+64)

/-- Savings consume surplus beside the auction. Buybacks split purchased COIN.
    The pinned setter checks savings ownership. It defers mint matching. -/
@[noinline] def setEconomics (input : Ptr) : SolanaM Unit := do
  let (vault,c,s,ix,program) ← Input.parse3 input
  SolanaM.require (ix.len == 5) Err.invalidInstructionData
  header vault c program
  AccountView.requireWritable c
  let savings ← loadU16 ix.ptr 1
  let buyback ← loadU16 ix.ptr 3
  let auction ← loadU16 (dataPtr c) 168
  SolanaM.require (savings.toUInt64 + auction.toUInt64 <= 10000 && buyback <= 10000)
    Err.invalidInstructionData
  let dest ← accountAt input s 2
  if savings > 0 then
    nonzeroKey (keyPtr dest)
    cleanToken dest
    ownedByAuthority dest c program
  resetSplit c
  storeU16 (dataPtr c) 189 savings
  storeU16 (dataPtr c) 191 buyback
  pubkeyCopy (dataPtr c+193) (keyPtr dest)
  clearPadding c

@[noinline] def validateSink (dest : AccountView) (mint escrow settle holding : Ptr) : SolanaM Unit := do
  let k := keyPtr dest
  check (!(← pubkeyEq k escrow))
  check (!(← pubkeyEq k settle))
  check (!(← pubkeyEq k holding))
  cleanToken dest
  same (dataPtr dest) mint

@[noinline] def emptyEscrow (acc authority mint : AccountView) : SolanaM Unit := do
  tokenAccount acc
  same (dataPtr acc) (keyPtr mint)
  same (dataPtr acc+32) (keyPtr authority)
  check ((← readDataU64 acc 64) == 0)

/-- Return the bump of the escrow that owns the two initially empty accounts. -/
@[noinline] def bookEscrow (c escrow : AccountView) (program : Ptr) : SolanaM UInt8 := do
  let w ← stackAlloc 88
  -- twap_book_escrow
  storeU64 w 32 0x6f6f625f70617774
  storeU64 w 40 0x776f726373655f6b
  seed w 0 (w+32) 16
  seed w 16 (keyPtr c) 32
  SolanaM.require ((← tryFindProgramAddress w 2 program (w+48) (w+80)) == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq (w+48) (keyPtr escrow)) Err.invalidSeeds
  loadU8 w 80

@[noinline] def createBook (vault c b sys : AccountView) (program : Ptr) : SolanaM UInt8 := do
  let w ← stackAlloc 120
  -- twap_book
  storeU64 w 64 0x6f6f625f70617774
  storeU64 w 72 0x6b
  seed w 0 (w+64) 9
  seed w 16 (keyPtr c) 32
  SolanaM.require ((← tryFindProgramAddress w 2 program (w+80) (w+112)) == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq (w+80) (keyPtr b)) Err.invalidSeeds
  SolanaM.require ((← dataLen b) == 0) Err.accountAlreadyInitialized
  AccountView.requireWritable b
  seed w 32 (w+112) 1
  seed w 48 w 3
  InsurancePoolProgram.createPda vault b sys program (w+48) 5996
  loadU8 w 112

/-- Tag 5 creates a current 32-slot auction book. The two reserves are u128.
    A send cutoff must cover the first round. Burn mode ignores that field. -/
@[noinline] def initBook (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 10) Err.notEnoughAccountKeys
  let (vault,c,b,es,ce,su,hs,coinSlot,usdSlot,ix,program) ← Input.parse9 input
  SolanaM.require (ix.len == 50 || ix.len == 58) Err.invalidInstructionData
  let x := ix.ptr
  let duration ← loadU64 x 33
  let mode ← loadU8 x 41
  SolanaM.require (((← loadU64 x 17) ||| (← loadU64 x 25)) != 0 &&
    duration != 0 && duration <= 0x7fffffffffffffff && mode <= 1) Err.invalidInstructionData
  let sysSlot ← nextCursor usdSlot
  let sys ← accountAt input sysSlot 9
  CPI.checkSystemProg sys
  header vault c program
  AccountView.requireNonDup b
  let escrow ← accountAt input es 3
  let coinEscrow ← accountAt input ce 4
  let settlement ← accountAt input su 5
  let holding ← accountAt input hs 6
  let coin ← accountAt input coinSlot 7
  let usd ← accountAt input usdSlot 8
  same (dataPtr c+8) (keyPtr coin)
  let escrowBump ← bookEscrow c escrow program
  emptyEscrow coinEscrow escrow coin
  emptyEscrow settlement escrow usd
  tokenAccount holding
  same (dataPtr holding) (keyPtr usd)
  ownedByAuthority holding c program
  let endSlot := (← getClockSlot) + duration
  SolanaM.require (endSlot >= duration) Err.arithmeticOverflow
  let cutoff ← if mode == 1 && ix.len == 58 then loadU64 x 50 else pure 0xffffffffffffffff
  SolanaM.require (cutoff >= endSlot) Err.invalidInstructionData
  let sink ← if mode == 1 then do
      SolanaM.require (n >= 11) Err.notEnoughAccountKeys
      let dest ← accountAt input (← nextCursor sysSlot) 10
      validateSink dest (keyPtr coin) (keyPtr coinEscrow) (keyPtr settlement) (keyPtr holding)
      pure (keyPtr dest)
    else pure (keyPtr sys)
  let bump ← createBook vault c b sys program
  let p := dataPtr b
  storeU64 p 0 0x314b4f4250415754
  pubkeyCopy (p+8) (keyPtr c)
  pubkeyCopy (p+40) (keyPtr coin)
  pubkeyCopy (p+72) (keyPtr usd)
  pubkeyCopy (p+104) (keyPtr coinEscrow)
  pubkeyCopy (p+136) (keyPtr settlement)
  -- The checked system program key supplies the all-zero burn destination.
  pubkeyCopy (p+168) sink
  storeU64 p 200 (← loadU64 x 1)
  storeU64 p 208 (← loadU64 x 9)
  storeU64 p 216 (← loadU64 x 17)
  storeU64 p 224 (← loadU64 x 25)
  storeU64 p 232 duration
  storeU64 p 240 endSlot
  storeU8 p 248 0
  storeU8 p 249 mode
  storeU8 p 250 bump
  storeU8 p 251 escrowBump
  pubkeyCopy (p+252) (keyPtr holding)
  storeU64 p 284 (← loadU64 x 42)
  storeU64 p 292 cutoff

@[inline] def writableBook (vault c b : AccountView) (program : Ptr) : SolanaM Unit := do
  header vault c program
  AccountView.requireNonDup b
  SolanaM.require (← pubkeyEq (ownerPtr b) program) Err.illegalOwner
  check (← isWritable b)
  check ((← dataLen b) >= 5996)
  check ((← readDataU64 b 0) == 0x314b4f4250415754)
  same (dataPtr b + 8) (keyPtr c)

/-- The send destination must hold the book's COIN and stay separate from
    escrow, settlement and holding. Burn mode always clears the destination. -/
@[noinline] def setCoinSink (input : Ptr) : SolanaM Unit := do
  let (vault,c,b,ix,program) ← Input.parse3 input
  SolanaM.require (ix.len == 2 || ix.len == 10) Err.invalidInstructionData
  let mode ← loadU8 ix.ptr 1
  SolanaM.require (mode <= 1) Err.invalidInstructionData
  writableBook vault c b program
  let p := dataPtr b
  if mode == 1 then
    SolanaM.require ((← Input.numAccounts input) >= 4) Err.notEnoughAccountKeys
    let dest ← accountAt input (← nextCursor b) 3
    validateSink dest (p+40) (p+104) (p+136) (p+252)
    let cutoff ← if ix.len == 10 then loadU64 ix.ptr 2 else pure 0xffffffffffffffff
    pubkeyCopy (p+168) (keyPtr dest)
    storeU64 p 292 cutoff
  else
    storeU64 p 168 0
    storeU64 p 176 0
    storeU64 p 184 0
    storeU64 p 192 0
    storeU64 p 292 0xffffffffffffffff
  storeU8 p 249 mode

@[inline] def changeBook (vault c b : AccountView) (ix : ByteSlice) (program : Ptr) : SolanaM Unit := do
  writableBook vault c b program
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
  authoritySeeds (w+800) (w+864) c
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
  let (n,_,data,_) ← Input.parseIxOnly input
  SolanaM.require (data.len > 0) Err.invalidInstructionData
  let tag ← loadU8 data.ptr 0
  if tag == 0 then return ← initConfig input
  if tag == 5 then return ← initBook input
  if tag == 10 then return ← setCoinSink input
  if tag == 14 then return ← setEconomics input
  if tag == 15 && n == 6 then return ← accept input
  if tag == 16 && (n == 7 || n == 14) then return ← recover input
  if tag == 2 || tag == 4 then
    let (vault,c,ix,program) ← Input.parse2 input
    changeConfig vault c ix program
  else
    SolanaM.require (tag == 6 || tag == 12) Err.invalidInstructionData
    let (vault,c,b,ix,program) ← Input.parse3 input
    changeBook vault c b ix program

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end DecisionGov.TwapProgram
