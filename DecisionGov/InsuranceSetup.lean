import DecisionGov.InsurancePoolProgram

/-! Current-layout asset-0 insurance pool, explicit Genesis window and
    co-signed transfer of the three v16 asset roles. -/
set_option autoImplicit false
namespace DecisionGov.InsuranceSetup
open LeanSVM LeanSVM.AccountView
open Adapter (check same seed requirePda)
open InsurancePoolProgram (preparePool createPda engineKey info)

@[noinline] def venue (market engine : AccountView) : SolanaM Unit := do
  engineKey engine
  same (ownerPtr market) (keyPtr engine)
  check ((← dataLen market) == 2987)
  check ((← readDataU64 market 0) == 0x5045524356313600)
  check ((← readDataU32 market 8) == 0x10010)
  check ((← readDataU32 market 498) == 1 && (← readDataU32 market 745) == 1)

/-- The vault must be the associated account of Percolator's vault PDA.
    Reuse the owner bytes only after checking the PDA itself. -/
@[inline] def checkVault (w : Ptr) (mint vault market engine : AccountView) : SolanaM Unit := do
  let token := ownerPtr vault
  check ((← loadU64 token 0) == CPI.TOKEN_PROG_W0)
  check ((← loadU64 token 8) == CPI.TOKEN_PROG_W1)
  check ((← loadU64 token 16) == CPI.TOKEN_PROG_W2)
  check ((← loadU64 token 24) == CPI.TOKEN_PROG_W3)
  check ((← dataLen vault) == 165)
  check ((← readDataU8 vault 108) == 1)
  check ((← readDataU32 vault 72) <= 1 && (← readDataU32 vault 109) <= 1)
  check ((← readDataU32 vault 129) <= 1)
  same (dataPtr vault) (keyPtr mint)
  same (dataPtr market + 48) (keyPtr mint)
  let authority := dataPtr vault + 32
  storeU64 w 120 0x746c756176
  seed w 0 (w+120) 5
  seed w 16 (keyPtr market) 32
  requirePda w 2 (keyPtr engine) authority
  -- ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL
  storeU64 w 128 0xf189244e8f25978c
  storeU64 w 136 0x830d8e1429103dbb
  storeU64 w 144 0x8410ffda99135a0b
  storeU64 w 152 0x59f8e9dbd87b8e04
  seed w 0 authority 32
  seed w 16 token 32
  seed w 32 (keyPtr mint) 32
  requirePda w 3 (w+128) (keyPtr vault)

@[inline] def voteAddress (w ix : Ptr) (vote coin pool : AccountView) : SolanaM Unit := do
  -- gv_config, coin, pool, bootstrap delay, deposit start
  storeU64 w 120 0x69666e6f635f7667
  storeU64 w 128 0x67
  seed w 0 (w+120) 9
  seed w 16 (keyPtr coin) 32
  seed w 32 (keyPtr pool) 32
  seed w 48 (ix+26) 8
  seed w 64 (ix+18) 8
  -- GenesisVote11111111111111111111111111111111
  storeU64 w 136 0x7994a5e62b700204
  storeU64 w 144 0xabdf424dbbcaa68f
  storeU64 w 152 0xfeef11c1d61f8d65
  storeU64 w 160 0xcbfb166b
  requirePda w 5 (w+136) (keyPtr vote)

@[noinline] def deadlineFor (ix : Ptr) : SolanaM UInt64 := do
  let window ← loadU64 ix 10
  let start ← loadU64 ix 18
  let delay ← loadU64 ix 26
  let deadline := start + window
  let finish := start + delay
  check (deadline > start && finish > start && deadline <= finish)
  check ((← getClockSlot) < deadline)
  return deadline

def init (input : Ptr) : SolanaM Unit := do
  check ((← Input.numAccounts input) == 9)
  let (payer,mint,pool,vault,market,engine,sys,vote,coin,ix,program) ← Input.parse9 input
  check (ix.len == 34)
  check ((← loadU8 ix.ptr 0) == 3 && (← loadU64 ix.ptr 1) == 0 && (← loadU8 ix.ptr 9) <= 1)
  AccountView.requireNonDup payer
  AccountView.requireNonDup mint
  AccountView.requireNonDup pool
  AccountView.requireNonDup vault
  AccountView.requireNonDup market
  AccountView.requireNonDup engine
  AccountView.requireNonDup sys
  AccountView.requireNonDup vote
  AccountView.requireNonDup coin
  SolanaM.require (← isSigner payer) Err.missingRequiredSignature
  check (← isWritable pool)
  let deadline ← deadlineFor ix.ptr
  venue market engine
  let w ← stackAlloc 264
  checkVault w mint vault market engine
  voteAddress w ix.ptr vote coin pool
  -- Before allocation the seeds refer to the instruction and account keys.
  -- Policy can be 0 or 1. Asset 0 supplies the zero insurance domain byte.
  storeU64 w 208 0x656764656c627573
  storeU64 w 216 0x6c6f6f705f72
  seed w 0 (w+208) 14
  seed w 16 (keyPtr mint) 32
  seed w 32 (ix.ptr+1) 8
  seed w 48 (keyPtr market) 32
  seed w 64 (keyPtr engine) 32
  seed w 80 (keyPtr coin) 32
  seed w 96 (ix.ptr+9) 1
  seed w 112 (ix.ptr+1) 1
  seed w 128 (ix.ptr+10) 8
  seed w 144 (ix.ptr+18) 8
  seed w 160 (ix.ptr+26) 8
  check ((← tryFindProgramAddress w 11 program (w+224) (w+256)) == 0)
  same (w+224) (keyPtr pool)
  seed w 176 (w+256) 1
  seed w 192 w 12
  createPda payer pool sys program (w+192) 272
  let p := dataPtr pool
  storeU64 p 0 0x314c4f4f50425553
  pubkeyCopy (p+8) (keyPtr mint)
  storeU64 p 40 0
  pubkeyCopy (p+48) (keyPtr vault)
  storeU64 p 80 0
  storeU64 p 88 (← loadU8 ix.ptr 9).toUInt64
  storeU8 p 89 (← loadU8 w 256)
  pubkeyCopy (p+96) (keyPtr market)
  pubkeyCopy (p+128) (keyPtr engine)
  pubkeyCopy (p+160) (keyPtr vote)
  storeU64 p 192 0
  storeU64 p 200 0
  pubkeyCopy (p+208) (keyPtr coin)
  storeU64 p 240 deadline
  storeU64 p 248 (← loadU64 ix.ptr 10)
  storeU64 p 256 (← loadU64 ix.ptr 18)
  storeU64 p 264 (← loadU64 ix.ptr 26)

@[inline] def rotate (w : Ptr) (kind : UInt8) : SolanaM Unit := do
  storeU8 w 307 kind
  let status ← sysInvokeSignedC w (w+136) 3 (w+688) 1
  SolanaM.require (status == 0) status

def accept (input : Ptr) : SolanaM Unit := do
  check ((← Input.numAccounts input) == 4)
  let (admin,pool,market,engine,ix,program) ← Input.parse4 input
  check (ix.len == 1)
  check ((← loadU8 ix.ptr 0) == 7)
  AccountView.requireNonDup admin
  AccountView.requireNonDup market
  AccountView.requireNonDup engine
  SolanaM.require (← isSigner admin) Err.missingRequiredSignature
  check (← isWritable market)
  SubledgerProgram.poolHeader pool program
  check ((← dataLen pool) == 272)
  check ((← readDataU64 pool 40) == 0 && (← readDataU8 pool 88) <= 1 && (← readDataU8 pool 90) == 0)
  same (dataPtr pool+96) (keyPtr market)
  same (dataPtr pool+128) (keyPtr engine)
  venue market engine
  let w ← stackAlloc 760
  preparePool w pool program
  info w 0 admin 0 1
  info w 1 pool 0 1
  info w 2 market 1 0
  -- Three infos end at 304. Use the unused fourth slot for the 36-byte
  -- UpdateAssetAuthority body, keeping all signer descriptors intact.
  storeU32 w 304 65
  pubkeyCopy (w+308) (keyPtr pool)
  CPI.writeInstruction w (keyPtr engine) (w+40) 3 (w+304) 36
  rotate w 1
  rotate w 2
  rotate w 0

end DecisionGov.InsuranceSetup
