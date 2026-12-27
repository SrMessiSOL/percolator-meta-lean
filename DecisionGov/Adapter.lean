import DecisionGov.Identities
import DecisionGov.Policy

/-! MetaDAO v0.6.0 decision markets for the pinned Percolator incentive consumer.
    All account identities are checked before publication. No token movement.
    Account order and stored Squads message are specified in README.md. -/

set_option autoImplicit false
namespace DecisionGov.Adapter
open LeanSVM LeanSVM.AccountView

@[inline] def requireFutarchy (key : Ptr) : SolanaM Unit := do
  check ((← loadU64 key 0) == 0x9cc85aef75e10bd7)
  check ((← loadU64 key 8) == 0x98e5ae04e6ee0c4f)
  check ((← loadU64 key 16) == 0x912bca4adf225b12)
  check ((← loadU64 key 24) == 0x78661236e367c505)

@[inline] def requireSquads (key : Ptr) : SolanaM Unit := do
  check ((← loadU64 key 0) == 0x6823e247cec48106)
  check ((← loadU64 key 8) == 0x09af87c85e55b1b8)
  check ((← loadU64 key 16) == 0xf5a36cb6fb7efc2e)
  check ((← loadU64 key 24) == 0xa8b79cacd468bf2f)

/-- Restrict to one direct call, no address table lookups or alternate layouts.
    Borsh in storage uses u32 vector lengths, unlike the create instruction. -/
@[inline] def committedMessage (v e f s t p : AccountView) (program ix : Ptr) : SolanaM Unit := do
  check ((← readDataU8 t 81) == 0)
  check ((← readDataU32 t 83) == 1)
  check ((← readDataU8 t 88) == 2)
  check ((← readDataU8 t 89) == 1)
  check ((← readDataU8 t 90) == 1)
  check ((← readDataU32 t 91) == 7)
  let d := dataPtr t
  same (d + 95) (keyPtr v)
  same (d + 127) (keyPtr e)
  same (d + 159) (keyPtr p)
  same (d + 191) program
  same (d + 223) (keyPtr f)
  same (d + 255) (keyPtr s)
  same (d + 287) (keyPtr t)
  check ((← readDataU32 t 319) == 1)
  check ((← readDataU8 t 323) == 3)
  check ((← readDataU32 t 324) == 6)
  check ((← readDataU32 t 328) == 0x05040100)
  check ((← readDataU8 t 332) == 6)
  check ((← readDataU8 t 333) == 2)
  let op ← loadU8 ix 0
  check ((← readDataU8 t 338) == (← loadU8 ix 0))
  same (d + 339) (ix + 1)
  check ((← readDataU64 t 371) == (← loadU64 ix 33))
  check ((← readDataU64 t 379) == (← loadU64 ix 41))
  if op == 0 then
    check ((← readDataU32 t 334) == 82)
    check ((← readDataU8 t 387) == (← loadU8 ix 49))
    same (d + 388) (ix + 50)
    check ((← readDataU32 t 420) == 0)
  else
    check ((← readDataU32 t 334) == 49)
    check ((← readDataU32 t 387) == 0)

/-- A fresh action fills a preallocated program-owned receipt. Only a later
    passed decision by the same DAO may change its status from 1 to 2. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  check ((← Input.numAccounts input) == 6)
  let (v, e, f, s, t, p, ix, program) ← Input.parse6 input
  AccountView.requireNonDup v
  AccountView.requireNonDup e
  AccountView.requireNonDup f
  AccountView.requireNonDup s
  AccountView.requireNonDup t
  AccountView.requireNonDup p
  SolanaM.require (ix.len == 49 || ix.len == 82) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    check (ix.len == 82)
    check ((← dataLen t) == 424)
    check ((← loadU8 ix.ptr 49) <= 2)
  else
    check (ix.len == 49)
    check ((← dataLen t) == 391)
  SolanaM.require (← isSigner v) Err.missingRequiredSignature
  SolanaM.require (← isSigner e) Err.missingRequiredSignature
  check (← isWritable p)
  same (ownerPtr p) program
  check ((← lamports p) != 0)
  check ((← dataLen p) == 144)
  check ((← dataLen f) == 354)
  check ((← dataLen s) >= 102)
  requireFutarchy (ownerPtr f)
  requireSquads (ownerPtr s)
  same (ownerPtr s) (ownerPtr t)
  check ((← readDataU64 f 0) == 0x21358874bbbd5e1a)
  check ((← readDataU64 s 0) == 0x21358874bbbd5e1a)
  check ((← readDataU64 t 0) == 0xcfa20e5164a2faa8)
  let n ← readDataU32 f 8
  let w ← loadU64 ix.ptr 33
  let slot ← getClockSlot
  let result ← readDataU8 f 52
  let status ← readDataU8 s 48
  let expiry ← loadU64 ix.ptr 41
  if op == 3 then
    check ((← readDataU32 p 0) == 0x50525647)
    same (dataPtr p + 8) (dataPtr f + 117)
    same (keyPtr p) (ix.ptr + 1)
    check (revocable result status n (← readDataU8 p 4) (← readDataU8 p 5)
      (← readDataU64 p 40) w slot expiry)
  else
    check (publishable result status op n (← readDataU64 p 0) w slot expiry)
    if op == 2 then
      check ((← loadU64 ix.ptr 1) == 0)
      check ((← loadU64 ix.ptr 9) == 0)
      check ((← loadU64 ix.ptr 17) == 0)
      check ((← loadU64 ix.ptr 25) == 0)
  -- The one approval must be by the DAO itself. The single-member vote
  -- is read before Squads changes Approved into Executed.
  check ((← readDataU32 s 58) == 1)
  same (dataPtr s + 62) (dataPtr f + 117)
  check ((← readDataU32 s 94) == 0)
  check ((← readDataU32 s 98) == 0)
  same (dataPtr f + 186) (keyPtr s)
  same (dataPtr s + 8) (dataPtr t + 8)
  check ((← readDataU64 s 40) == (← readDataU64 t 72))
  committedMessage v e f s t p program ix.ptr
  identities v e f s t
  -- Publish only after all checks. No fictitious vote counts.
  if op == 3 then
    writeDataU8 p 4 2
  else
    writeDataU64 p 0 ((0x0000000150525647 : UInt64) ||| (op.toUInt64 <<< 40))
    pubkeyCopy (dataPtr p + 8) (dataPtr f + 117)
    writeDataU64 p 40 n.toUInt64
    pubkeyCopy (dataPtr p + 48) (ix.ptr + 1)
    if op == 0 then
      writeDataU8 p 6 (← loadU8 ix.ptr 49)
      pubkeyCopy (dataPtr p + 80) (ix.ptr + 50)
    else
      writeDataU64 p 80 0
      writeDataU64 p 88 0
      writeDataU64 p 96 0
      writeDataU64 p 104 0
    writeDataU64 p 112 w
    writeDataU64 p 120 slot
    writeDataU64 p 128 0
    writeDataU64 p 136 0

end DecisionGov.Adapter
