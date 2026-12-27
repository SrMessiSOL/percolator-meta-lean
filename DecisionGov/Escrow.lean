import LeanSVM.CPI

/-!
  Executable Solana experiment. A fixed COIN vault and a separate, refundable
  quote pool share a config-bound PDA. The pool has no insurance exposure.
  All slots come from Clock. No external signer can select the sealed plan.
  See ESCROW.md for the complete account and instruction layouts.
-/
set_option autoImplicit false
namespace DecisionGov.Escrow
open LeanSVM LeanSVM.AccountView

@[inline] def check (ok : Bool) : SolanaM Unit :=
  SolanaM.require ok Err.invalidAccountData

@[inline] def same (a b : Ptr) : SolanaM Unit := do
  check (← pubkeyEq a b)

@[noinline] def zeroKey (k : Ptr) : SolanaM Bool := do
  let a ← loadU64 k 0
  let b ← loadU64 k 8
  let c ← loadU64 k 16
  let d ← loadU64 k 24
  return (a ||| b ||| c ||| d) == 0

/-- Lexicographic order on four little-endian u64 words makes duplicates impossible. -/
@[noinline] def increasing (a b : Ptr) : SolanaM Unit := do
  let x ← loadU64 a 0
  let y ← loadU64 b 0
  if x != y then return ← check (x < y)
  let x ← loadU64 a 8
  let y ← loadU64 b 8
  if x != y then return ← check (x < y)
  let x ← loadU64 a 16
  let y ← loadU64 b 16
  if x != y then return ← check (x < y)
  check ((← loadU64 a 24) < (← loadU64 b 24))

@[noinline] def config (c : AccountView) (pid : Ptr) : SolanaM Unit := do
  same (ownerPtr c) pid
  let size ← dataLen c
  check (size == 256 || size == 384)
  check ((← readDataU64 c 0) == 0x31474643)

@[noinline] def plan (c p : AccountView) (pid : Ptr) : SolanaM Unit := do
  same (ownerPtr p) pid
  check ((← dataLen p) >= 224)
  check ((← readDataU64 p 0) == 0x314e4c50)
  same (dataPtr p + 8) (keyPtr c)
  let cap ← readDataU64 p 72
  check (cap > 0 && cap <= 10000)
  check ((← dataLen p) == 176 + cap * 48)

@[noinline] def full (c p : AccountView) : SolanaM Unit := do
  check ((← readDataU64 p 80) == (← readDataU64 p 72))
  check ((← readDataU64 p 88) == (← readDataU64 c 144))

@[noinline] def ballot (c b who : AccountView) (pid : Ptr) : SolanaM Unit := do
  AccountView.requireSigner who
  AccountView.requireWritable b
  same (ownerPtr b) pid
  check ((← dataLen b) == (if (← dataLen c) == 384 then 160 else 128))
  check ((← readDataU64 b 0) == 0x314c4142)
  same (dataPtr b + 8) (keyPtr c)
  same (dataPtr b + 40) (keyPtr who)

@[inline] def seed (buf off addr len : UInt64) : SolanaM Unit := do
  storeU64 buf off addr
  storeU64 buf (off + 8) len

/-- The same config signs only for its two pinned vaults. -/
@[noinline] def custody (c auth : AccountView) (pid : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 80
  storeU32 buf 0 0x314e4547
  seed buf 8 buf 4
  seed buf 24 (keyPtr c) 32
  check ((← tryFindProgramAddress (buf + 8) 2 pid (buf + 40) (buf + 72)) == 0)
  same (buf + 40) (keyPtr auth)
  loadU8 buf 72

@[noinline] def mint (m tok : AccountView) : SolanaM Unit := do
  same (ownerPtr m) (keyPtr tok)
  check ((← dataLen m) == 82)
  check ((← readDataU8 m 45) == 1)

@[noinline] def tokenAccount (a m who tok : AccountView) : SolanaM Unit := do
  same (ownerPtr a) (keyPtr tok)
  check ((← dataLen a) == 165)
  same (dataPtr a) (keyPtr m)
  same (dataPtr a + 32) (keyPtr who)
  check ((← readDataU8 a 108) == 1)

@[noinline] def vault (a m auth tok : AccountView) : SolanaM Unit := do
  mint m tok
  tokenAccount a m auth tok
  check ((← readDataU32 a 72) == 0)   -- delegate
  check ((← readDataU32 a 109) == 0)  -- native reserve
  check ((← readDataU32 a 129) == 0)  -- close authority

@[noinline] def initConfig (input : Ptr) : SolanaM Unit := do
  let (c, coin, v, auth, quoteMint, qv, tok, ix, pid) ← Input.parseStrict7 input
  check (ix.len == 25 || ix.len == 153)
  let op ← loadU8 ix.ptr 0
  AccountView.requireSigner c
  AccountView.requireWritable c
  same (ownerPtr c) pid
  check ((← dataLen c) == ix.len + 231)
  check ((← readDataU64 c 0) == 0)
  if ix.len == 153 then
    check (op == 11)
    check (!(← zeroKey (ix.ptr + 25)))
    check (!(← zeroKey (ix.ptr + 57)))
    check (!(← zeroKey (ix.ptr + 89)))
    check (!(← zeroKey (ix.ptr + 121)))
    pubkeyCopy (dataPtr c + 256) (ix.ptr + 25)
    pubkeyCopy (dataPtr c + 288) (ix.ptr + 57)
    pubkeyCopy (dataPtr c + 320) (ix.ptr + 89)
    pubkeyCopy (dataPtr c + 352) (ix.ptr + 121)
  else check (op == 0)
  CPI.checkTokenProg tok
  let _ ← custody c auth pid
  vault v coin auth tok
  vault qv quoteMint auth tok
  check ((← readDataU32 coin 0) == 0)
  check ((← readDataU32 coin 46) == 0)
  let supply ← readDataU64 coin 36
  check (supply > 0 && (← readDataU64 v 64) == supply)
  check ((← readDataU64 qv 64) == 0)
  let w ← loadU64 ix.ptr 1
  let d ← loadU64 ix.ptr 9
  let duration ← loadU64 ix.ptr 17
  let now ← getClockSlot
  let stop := now + d
  check (w > 0 && w <= d && duration > 0)
  check (stop > now && stop + w > stop)
  writeDataU64 c 0 0x31474643
  pubkeyCopy (dataPtr c + 16) (keyPtr coin)
  pubkeyCopy (dataPtr c + 48) (keyPtr v)
  pubkeyCopy (dataPtr c + 80) (keyPtr quoteMint)
  pubkeyCopy (dataPtr c + 112) (keyPtr qv)
  writeDataU64 c 144 supply
  writeDataU64 c 152 (now + w)
  writeDataU64 c 160 stop
  writeDataU64 c 168 (stop + w)
  writeDataU64 c 176 duration

/-- LP terms are part of a proposal's immutable content. A vote never
    grants permission to spend the recipient's wallet or the quote pool. -/
@[noinline] def terms (p : AccountView) (ix cap : Ptr) : SolanaM Unit := do
  let mode ← loadU64 ix 9
  let idx ← loadU64 ix 49
  let coins ← loadU64 ix 57
  let floor ← loadU64 ix 65
  let policy ← loadU64 ix 73
  if mode == 0 then
    check (← zeroKey (ix + 17))
    check ((idx ||| coins ||| floor ||| policy) == 0)
  else
    check (mode <= 2 && idx < cap && coins > 0 && floor > 0 && policy <= 1)
    check (!(← zeroKey (ix + 17)))
  writeDataU64 p 104 mode
  pubkeyCopy (dataPtr p + 112) (ix + 17)
  writeDataU64 p 144 idx
  writeDataU64 p 152 coins
  writeDataU64 p 160 floor
  writeDataU64 p 168 policy

@[noinline] def propose (input : Ptr) : SolanaM Unit := do
  let (c, p, creator, ix, pid) ← Input.parseStrict3 input
  config c pid
  AccountView.requireSigner creator
  AccountView.requireWritable p
  check ((← getClockSlot) < (← readDataU64 c 160))
  check (ix.len > 0)
  let op ← loadU8 ix.ptr 0
  if op == 1 then
    check (ix.len == 81)
    AccountView.requireSigner p
    same (ownerPtr p) pid
    let cap ← loadU64 ix.ptr 1
    check (cap > 0 && cap <= 10000)
    check ((← dataLen p) == 176 + cap * 48)
    check ((← readDataU64 p 0) == 0)
    terms p ix.ptr cap
    writeDataU64 p 0 0x314e4c50
    pubkeyCopy (dataPtr p + 8) (keyPtr c)
    pubkeyCopy (dataPtr p + 40) (keyPtr creator)
    writeDataU64 p 72 cap
  else
    check (op == 2 && ix.len == 41)
    plan c p pid
    same (dataPtr p + 40) (keyPtr creator)
    let cap ← readDataU64 p 72
    let n ← readDataU64 p 80
    check (n < cap)
    -- The cap check above bounds n below 10,000. Expose that bound to the backend.
    let entry := dataPtr p + 176 + (n &&& 0x3fff) * 48
    let recipient := ix.ptr + 1
    check (!(← zeroKey recipient))
    if n > 0 then increasing (entry - 48) recipient
    let qty ← loadU64 ix.ptr 33
    let prev ← readDataU64 p 88
    let total := prev + qty
    let supply ← readDataU64 c 144
    check (total > prev && total <= supply)
    if n + 1 == cap then check (total == supply)
    else check (total < supply)
    if (← readDataU64 p 104) != 0 && n == (← readDataU64 p 144) then
      same recipient (dataPtr p + 112)
      check (qty >= (← readDataU64 p 152))
    pubkeyCopy entry recipient
    storeU64 entry 32 qty
    writeDataU64 p 80 (n + 1)
    writeDataU64 p 88 total

/-- Allocate and assign an already rent-funded voter PDA using a four-seed signer. -/
@[noinline] def createBallot (c b who sys : AccountView) (pid : Ptr) : SolanaM Unit := do
  CPI.checkSystemProg sys
  same (ownerPtr b) (keyPtr sys)
  check ((← dataLen b) == 0 && (← lamports b) > 0)
  let work ← stackAlloc 96
  storeU32 work 0 0x314c4142
  seed work 8 work 4
  seed work 24 (keyPtr c) 32
  seed work 40 (keyPtr who) 32
  check ((← tryFindProgramAddress (work + 8) 3 pid (work + 56) (work + 88)) == 0)
  same (work + 56) (keyPtr b)
  let buf ← stackAlloc 240
  let metas := buf + 40
  let infos := buf + 56
  let args := buf + 112
  let seeds ← CPI.writePdaSigner4 (buf + 152) 0x314c4142 (keyPtr c) (keyPtr who) (← loadU8 work 88)
  CPI.writeMeta metas b 1 1
  CPI.writeAccountInfo infos b
  storeU32 args 0 8
  let positionSize : UInt64 := if (← dataLen c) == 384 then 160 else 128
  storeU64 args 4 positionSize
  CPI.writeInstruction buf (keyPtr sys) metas 1 args 12
  let rc ← sysInvokeSignedC buf infos 1 seeds 1
  SolanaM.require (rc == 0) rc
  check ((← dataLen b) == positionSize)
  CPI.writeAccountInfo infos b
  storeU32 args 0 1
  pubkeyCopy (args + 4) pid
  CPI.writeInstruction buf (keyPtr sys) metas 1 args 36
  let rc ← sysInvokeSignedC buf infos 1 seeds 1
  SolanaM.require (rc == 0) rc
  same (ownerPtr b) pid
  writeDataU64 b 0 0x314c4142
  pubkeyCopy (dataPtr b + 8) (keyPtr c)
  pubkeyCopy (dataPtr b + 40) (keyPtr who)

/-- Replace the entire prior contribution, never a caller-supplied delta. -/
@[noinline] def recordVote (c b p : AccountView) (ix : Ptr) (op : UInt8) : SolanaM Unit := do
  let nonce ← readDataU64 b 88
  check ((← loadU64 ix 1) == nonce)
  let old ← readDataU64 b 80
  let voted ← readDataU64 c 184
  let support ← readDataU64 p 96
  check (old <= support && support <= voted)
  if old > 0 then
    same (dataPtr b + 96) (keyPtr p)
    check (nonce < 0xffffffffffffffff)
    writeDataU64 b 88 (nonce + 1)
  if op == 7 then
    check (old > 0)
    writeDataU64 b 80 0
    writeDataU64 c 184 (voted - old)
    writeDataU64 p 96 (support - old)
  else
    check ((← getClockSlot) < (← readDataU64 c 160))
    let qty ← readDataU64 b 72
    check (qty > 0 && qty == (← loadU64 ix 9))
    let live ← readDataU64 c 192
    check (voted <= live && qty <= live - (voted - old))
    pubkeyCopy (dataPtr b + 96) (keyPtr p)
    writeDataU64 b 80 qty
    writeDataU64 c 184 (voted - old + qty)
    writeDataU64 p 96 (support - old + qty)

@[noinline] def vote (input : Ptr) : SolanaM Unit := do
  let (c, b, who, p, ix, pid) ← Input.parseStrict4 input
  config c pid
  AccountView.requireSigner who
  AccountView.requireWritable b
  check (ix.len > 0)
  let op ← loadU8 ix.ptr 0
  if op == 3 then
    check (ix.len == 1 && (← getClockSlot) < (← readDataU64 c 152))
    createBallot c b who p pid
  else
    check ((op == 6 && ix.len == 17) || (op == 7 && ix.len == 9))
    AccountView.requireWritable c
    AccountView.requireWritable p
    ballot c b who pid
    plan c p pid
    full c p
    recordVote c b p ix.ptr op

@[noinline] def trigger (input : Ptr) : SolanaM Unit := do
  let (c, p, ix, pid) ← Input.parseStrict2 input
  check (ix.len == 1)
  check ((← loadU8 ix.ptr 0) == 8)
  config c pid
  AccountView.requireWritable c
  plan c p pid
  full c p
  check ((← readDataU64 c 8) == 0)
  let slot ← getClockSlot
  check (slot >= (← readDataU64 c 160) && slot < (← readDataU64 c 168))
  let live ← readDataU64 c 192
  let voted ← readDataU64 c 184
  let support ← readDataU64 p 96
  check (support <= voted && voted <= live)
  check (voted > (live >>> 1) && support > (voted >>> 1))
  let deadline := slot + (← readDataU64 c 176)
  writeDataU64 c 232 (if deadline < slot then 0xffffffffffffffff else deadline)
  pubkeyCopy (dataPtr c + 200) (keyPtr p)
  writeDataU64 c 8 1

/-- Claim exactly one immutable entry. Only its owner may choose the
    destination, and the token account must itself belong to that owner. -/
@[noinline] def consume (c p who : AccountView) (pid idx : Ptr) : SolanaM UInt64 := do
  plan c p pid
  AccountView.requireWritable p
  same (dataPtr c + 200) (keyPtr p)
  check ((← readDataU64 c 8) == 1)
  check ((← getClockSlot) < (← readDataU64 c 232))
  check (idx < (← readDataU64 p 72))
  let entry := dataPtr p + 176 + (idx &&& 0x3fff) * 48
  same entry (keyPtr who)
  check ((← loadU64 entry 40) == 0)
  let qty ← loadU64 entry 32
  let paid ← readDataU64 c 240
  check (qty > 0 && paid + qty > paid && paid + qty <= (← readDataU64 c 144))
  storeU64 entry 40 1
  writeDataU64 c 240 (paid + qty)
  return qty

@[noinline] def movement (input : Ptr) : SolanaM Unit := do
  let (c, b, who, m, v, auth, tok, dest, ix, pid) ← Input.parseStrict8 input
  check (ix.len == 9)
  let op ← loadU8 ix.ptr 0
  let arg ← loadU64 ix.ptr 1
  config c pid
  AccountView.requireWritable c
  AccountView.requireSigner who
  AccountView.requireWritable v
  AccountView.requireWritable dest
  CPI.checkTokenProg tok
  let bump ← custody c auth pid
  vault v m auth tok
  tokenAccount dest m who tok
  let decimals ← readDataU8 m 44
  if op == 9 then
    same (dataPtr c + 16) (keyPtr m)
    same (dataPtr c + 48) (keyPtr v)
    let qty ← consume c b who pid arg
    CPI.tokenTransferCheckedSigned tok v m dest auth qty decimals 0x314e4547 (keyPtr c) bump
  else
    -- A receipt-backed ballot can never be funded or redeemed at par.
    check ((← dataLen c) == 256)
    check ((op == 4 || op == 5) && arg > 0)
    same (dataPtr c + 80) (keyPtr m)
    same (dataPtr c + 112) (keyPtr v)
    ballot c b who pid
    let total ← readDataU64 c 192
    let held ← readDataU64 b 72
    check (held <= total && total <= (← readDataU64 v 64))
    if op == 4 then
      check ((← getClockSlot) < (← readDataU64 c 152))
      check (total + arg > total)
      writeDataU64 c 192 (total + arg)
      writeDataU64 b 72 (held + arg)
      CPI.tokenTransferChecked tok dest m v who arg decimals
    else
      check (arg <= held && (← readDataU64 b 80) == 0)
      writeDataU64 c 192 (total - arg)
      writeDataU64 b 72 (held - arg)
      CPI.tokenTransferCheckedSigned tok v m dest auth arg decimals 0x314e4547 (keyPtr c) bump

@[noinline] def expire (input : Ptr) : SolanaM Unit := do
  let (c, m, v, auth, tok, ix, pid) ← Input.parseStrict5 input
  check (ix.len == 1)
  check ((← loadU8 ix.ptr 0) == 10)
  config c pid
  AccountView.requireWritable c
  AccountView.requireWritable m
  AccountView.requireWritable v
  check ((← readDataU64 c 8) == 1)
  check ((← getClockSlot) >= (← readDataU64 c 232))
  same (dataPtr c + 16) (keyPtr m)
  same (dataPtr c + 48) (keyPtr v)
  CPI.checkTokenProg tok
  let bump ← custody c auth pid
  vault v m auth tok
  let supply ← readDataU64 c 144
  let paid ← readDataU64 c 240
  check (paid <= supply)
  let outstanding := supply - paid
  check (outstanding <= (← readDataU64 v 64))
  writeDataU64 c 248 outstanding
  writeDataU64 c 8 2
  if outstanding > 0 then
    CPI.tokenBurnSigned tok v m auth outstanding 0x314e4547 (keyPtr c) bump

def entrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 7 then return ← initConfig input
  if n == 3 then return ← propose input
  if n == 4 then return ← vote input
  if n == 2 then return ← trigger input
  if n == 8 then return ← movement input
  check (n == 5)
  expire input

end DecisionGov.Escrow
