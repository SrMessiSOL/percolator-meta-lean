import DecisionGov.GenesisAddresses
import LeanSVM.Verify.DslPubkeyQuery

/-! Genesis Vote tag 3. The current ABI supports first backing, refresh and
    retraction. Historical configurations expose only the unlock operation. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslMultiWrite
accounts BallotRoles := voter, cfg, ballot, proposal, position, pool, sysProg, subledger
open BallotRoles

private abbrev invalid := Err.invalidAccountData
private abbrev wrongVote := Err.invalidInstructionData
private abbrev ballotDisc : UInt64 := 0x31544f4c41425647 -- GVBALOT1
@[dsl_unroll] private abbrev positionSpec : AccountSpec (Fin count) :=
  { minSize := 97, magic := some (0, 0x3130534f50425553) } -- SUBPOS01

@[inline, dsl_unroll] def checkPosition : Query (Fin count) 2 Unit := do
  Query.check (← same (.field cfg 104) (.account subledger)) invalid
  Query.check (← same (.field cfg 104) (.owner position)) Err.illegalOwner
  Query.check (← same (.field cfg 104) (.owner pool)) Err.illegalOwner
  Query.check (← same (.field cfg 136) (.account pool)) invalid
  Query.check (← same (.field position 8) (.account pool)) invalid
  Query.check (← same (.field position 40) (.account voter)) invalid

structure Tally where
  lo : UInt64
  hi : UInt64
  principal : UInt64

structure BallotData where
  who : Pubkey
  target : Pubkey
  live : Bool
  globalVotes : Tally
  support : Tally
  previous : Tally
  principal : UInt64
  outstanding : UInt64
  deadline : UInt64
  cfgTail : UInt64
  proposalTail : UInt64

structure BallotUpdate where
  globalVotes : Tally
  support : Tally
  amount : UInt64
  nextNonce : UInt64

/-- Rust subtracts the previous contribution before adding the new one.
    A weight spans two words. The new weight is the u64 principal widened
    to u128. Carry into the high word is allowed unless it too overflows. -/
@[inline, dsl_unroll] def retally (total old : Tally) (amount : UInt64) : Scalar Tally := do
  Scalar.require (total.hi > old.hi || (total.hi == old.hi && total.lo >= old.lo)) invalid
  Scalar.require (total.principal >= old.principal) invalid
  let lo := total.lo - old.lo
  let hi := total.hi - old.hi - (if total.lo < old.lo then 1 else 0)
  let principal := total.principal - old.principal
  let nextLo := lo + amount
  let nextHi := hi + (if nextLo < lo then 1 else 0)
  let nextPrincipal := principal + amount
  Scalar.require (nextHi >= hi && nextPrincipal >= principal) Err.arithmeticOverflow
  return ⟨nextLo, nextHi, nextPrincipal⟩

@[inline, dsl_unroll] def computeVote (back : Bool) (nonce : UInt64)
    (d : BallotData) (slot : UInt64) : Scalar BallotUpdate := do
  Scalar.require (!back || slot < d.deadline) wrongVote
  Scalar.require (back || d.live) wrongVote
  Scalar.require (!back || d.principal != 0) invalid
  let amount := if back then d.principal else 0
  let support ← retally d.support d.previous amount
  let globalVotes ← retally d.globalVotes d.previous amount
  let nextNonce := nonce + (if d.live then 1 else 0)
  Scalar.require (nextNonce >= nonce) Err.arithmeticOverflow
  return ⟨globalVotes, support, amount, nextNonce⟩

@[inline, dsl_unroll] def readVoteSource (back : Bool) (expected : UInt64) :
    Query (Fin count) 2 UInt64 := do
  let sealed ← byte cfg 257
  let refund ← byte cfg 258
  Query.check (sealed <= 1 && refund <= 1 && (sealed == 0 || refund == 0)) invalid
  let executed ← byte proposal 96
  Query.check (executed <= 1 && (!back || executed == 0)) invalid
  Query.check (← same (.field proposal 8) (.account cfg)) invalid
  checkPosition
  let principal ← word position 72
  Query.check (!back || principal == expected) wrongVote
  return principal

/-- Rust validates the backing authorization before requesting even a
    temporary System allocation. Nonce and tally checks follow creation. -/
@[inline, dsl_unroll] def beforeAllocation (expected : UInt64) :
    Handler 0 (Fin count) 2 UInt64 Unit where
  targets := Fin.elim0
  specs := [(voter, { signer := true }),
    (cfg, { owner := .program, minSize := 264, magic := some (0, 0x3147464e4f435647) }),
    (proposal, { owner := .program, minSize := 112, magic := some (0, 0x3156504f52505647) }),
    (position, positionSpec), (pool, { minSize := 88, magic := some (0, 0x314c4f4f50425553) })]
  read := do
    let _ ← readVoteSource true expected
    word cfg 233
  compute := fun deadline slot => Scalar.require (slot < deadline) wrongVote
  fields := Fin.elim0
  event := fun deadline slot _ => ⟨3, slot, deadline, 0, 0⟩

@[inline, dsl_unroll] def readVote (fresh back : Bool) (nonce expected : UInt64) :
    Query (Fin count) 2 BallotData := do
  let principal ← readVoteSource back expected
  -- Fresh accounts are zero-filled by the System Program. Existing blank
  -- program-owned accounts must not be treated as freshly allocated.
  Query.check (fresh || (← word ballot 0) == ballotDisc) invalid
  Query.check (fresh || (← same (.field ballot 8) (.account voter))) Err.illegalOwner
  let live ← pubkeyFieldNonZero ballot 40
  Query.check (!live || (← same (.field ballot 40) (.account proposal))) wrongVote
  Query.check ((← word ballot 96) == nonce) wrongVote
  let lo ← word ballot 72
  let hi ← word ballot 80
  let old ← word ballot 88
  return ⟨← readKey voter, ← readKey proposal, live,
    ⟨← word cfg 208, ← word cfg 216, ← word cfg 200⟩,
    ⟨← word proposal 72, ← word proposal 80, ← word proposal 88⟩,
    ⟨if live then lo else 0, if live then hi else 0, if live then old else 0⟩,
    principal, ← word pool 80, ← word cfg 233, ← word cfg 256, ← word proposal 104⟩

@[inline, dsl_unroll] def writeBallot (back : Bool) (d : BallotData) (b : BallotUpdate) : Writes :=
  Writes.put 0 ballotDisc <| putPubkey 8 d.who <|
  Writes.put 40 (if back then d.target.w0 else 0) <|
  Writes.put 48 (if back then d.target.w1 else 0) <|
  Writes.put 56 (if back then d.target.w2 else 0) <|
  Writes.put 64 (if back then d.target.w3 else 0) <|
  Writes.put 72 b.amount <| Writes.put 80 0 <| Writes.put 88 b.amount <|
  Writes.put 96 b.nextNonce <| Writes.put 104 0 <| Writes.put 112 0 Writes.nil

@[inline, dsl_unroll] def writeConfigVotes (d : BallotData) (b : BallotUpdate) : Writes :=
  Writes.put 200 b.globalVotes.principal <| Writes.put 208 b.globalVotes.lo <|
  Writes.put 216 b.globalVotes.hi <| Writes.put 224 d.outstanding <|
  Writes.put 256 (d.cfgTail &&& 0xffffff) Writes.nil

@[inline, dsl_unroll] def writeSupport (d : BallotData) (b : BallotUpdate) : Writes :=
  Writes.put 72 b.support.lo <| Writes.put 80 b.support.hi <| Writes.put 88 b.support.principal <|
  Writes.put 104 (d.proposalTail &&& 0xffffffffff) Writes.nil

@[inline, dsl_unroll] def castBallot (fresh back : Bool) (nonce expected : UInt64) :
    Handler 3 (Fin count) 2 BallotData BallotUpdate where
  targets := vec3 cfg ballot proposal
  distinct := [(cfg, ballot), (cfg, proposal), (ballot, proposal)]
  specs := [(voter, { signer := true }),
    (cfg, { owner := .program, writable := true, minSize := 264, magic := some (0, 0x3147464e4f435647) }),
    (ballot, { owner := .program, writable := true, minSize := 120 }),
    (proposal, { owner := .program, writable := true, minSize := 112, magic := some (0, 0x3156504f52505647) }),
    (position, positionSpec), (pool, { minSize := 88, magic := some (0, 0x314c4f4f50425553) })]
  read := readVote fresh back nonce expected
  compute := computeVote back nonce
  fields := fun i d _ b => vec3 (writeConfigVotes d b) (writeBallot back d b) (writeSupport d b) i
  event := fun _ slot b => ⟨3, slot, b.amount, b.nextNonce, b.globalVotes.principal⟩

/-- Legacy retract never interprets proposal data, pool contents or the old
    tallies. Only clear [40,88) or [40,96), preserving all other bytes. -/
@[inline, dsl_unroll] def legacyBallot (short : Bool) : Handler 1 (Fin count) 2 Unit Unit where
  targets := fun _ => ballot
  specs := [(voter, { signer := true }),
    (cfg, { owner := .program, minSize := 232, magic := some (0, 0x3147464e4f435647) }),
    (ballot, { owner := .program, writable := true, minSize := 112, magic := some (0, ballotDisc) }),
    (proposal, { owner := .program }), (position, positionSpec)]
  read := do
    Query.check ((← ixLen) == 2 && (← argByteAt 1) == 2) wrongVote
    let n ← Query.size cfg
    Query.check (if short then n == 232 else n == 240 || n == 248) invalid
    Query.check ((← Query.size ballot) == (if short then 112 else 120)) invalid
    checkPosition
    Query.check (← same (.field ballot 8) (.account voter)) Err.illegalOwner
    Query.check (← pubkeyFieldNonZero ballot 40) wrongVote
    Query.check (← same (.field ballot 40) (.account proposal)) wrongVote
  compute := fun _ _ => pure ()
  fields := fun _ _ _ _ =>
    Writes.put 40 0 <| Writes.put 48 0 <| Writes.put 56 0 <| Writes.put 64 0 <|
    Writes.put 72 0 <| Writes.put 80 0 <| (if short then Writes.nil else Writes.put 88 0 Writes.nil)
  event := fun _ slot _ => ⟨3, slot, 0, 0, 0⟩


open LeanSVM.AccountView DecisionGov.Adapter in
@[noinline] private def positionPda (program poolKey voterKey expected : Ptr) : SolanaM Unit := do
  let w ← stackAlloc 152
  storeU64 w 120 0x656764656c627573
  storeU64 w 128 0x697469736f705f72
  storeU16 w 136 0x6e6f -- subledger_position
  seed w 0 (w+120) 18
  seed w 16 poolKey 32
  seed w 32 voterKey 32
  requirePda w 3 program expected

open LeanSVM.AccountView DecisionGov.Adapter in
/-- The oldest config accepts exactly one matching authority, derived with
    or without the pool key. Later legacy layouts require the pool key. -/
@[noinline] private def legacySigner (program config : Ptr) (short : Bool) : SolanaM Bool := do
  let w ← stackAlloc 152
  let d := dataPtr config
  let bump ← if short then loadU8 d 224 else loadU8 d 232
  storeU64 w 120 0x69666e6f635f7667
  storeU8 w 128 0x67 -- gv_config
  seed w 0 (w+120) 9
  seed w 16 (d+8) 32
  seed w 32 (d+136) 32
  check ((← tryFindProgramAddress w 3 program (w+80) (w+112)) == 0)
  let byPool := (← pubkeyEq (w+80) (keyPtr config)) && (← loadU8 w 112) == bump
  if short then
    check ((← tryFindProgramAddress w 2 program (w+80) (w+112)) == 0)
    let byCoin := (← pubkeyEq (w+80) (keyPtr config)) && (← loadU8 w 112) == bump
    check (byCoin != byPool)
  else
    check byPool
  return byPool

/-- SetVoteLock has four metas. Pass the subledger executable as the
    fifth account info. The signer is the config, never the ballot. -/
@[inline] private def setVoteLock (auth subPool pos owner subProg signers : Ptr)
    (lock : UInt8) : SolanaM Unit := do
  let w ← stackAlloc 392
  CPI.writeMeta (w+40) auth 0 1
  CPI.writeMeta (w+56) subPool 0 0
  CPI.writeMeta (w+72) pos 1 0
  CPI.writeMeta (w+88) owner 0 1
  CPI.writeAccountInfo (w+104) auth
  CPI.writeAccountInfo (w+160) subPool
  CPI.writeAccountInfo (w+216) pos
  CPI.writeAccountInfo (w+272) owner
  CPI.writeAccountInfo (w+328) subProg
  storeU8 w 384 6
  storeU8 w 385 lock
  CPI.writeInstruction w (AccountView.keyPtr subProg) (w+40) 4 (w+384) 2
  let status ← sysInvokeSignedC w (w+104) 5 signers 1
  SolanaM.require (status == 0) status

-- Each signer shape has its own frame. All seed offsets and lengths
-- must be statically visible to the LeanSVM stack checker at each CPI.
@[noinline] private def lockCurrent (auth subPool pos owner subProg : Ptr)
    (lock : UInt8) : SolanaM Unit := do
  let w ← stackAlloc 152
  configSigner w (AccountView.dataPtr auth)
  setVoteLock auth subPool pos owner subProg (w+136) lock

open DecisionGov.Adapter in
@[inline] private def legacyPrefix (w auth : Ptr) : SolanaM Unit := do
  storeU64 w 120 0x69666e6f635f7667
  storeU8 w 128 0x67
  seed w 0 (w+120) 9
  seed w 16 (AccountView.dataPtr auth+8) 32

open DecisionGov.Adapter in
@[noinline] private def unlockPool (auth subPool pos owner subProg : Ptr) : SolanaM Unit := do
  let w ← stackAlloc 152
  let d := AccountView.dataPtr auth
  legacyPrefix w auth
  seed w 32 (d+136) 32
  seed w 48 (if (← AccountView.dataLen auth) == 232 then d+224 else d+232) 1
  seed w 136 w 4
  setVoteLock auth subPool pos owner subProg (w+136) 0

open DecisionGov.Adapter in
@[noinline] private def unlockCoin (auth subPool pos owner subProg : Ptr) : SolanaM Unit := do
  let w ← stackAlloc 152
  legacyPrefix w auth
  seed w 32 (AccountView.dataPtr auth+224) 1
  seed w 136 w 3
  setVoteLock auth subPool pos owner subProg (w+136) 0

-- Keep the optional wire reads and the conditional allocation separate.
-- Each helper returns its one live SVM state directly to the caller.
@[noinline] private def readVoteArg (ptr off : Ptr) (present : Bool) : SolanaM UInt64 :=
  if present then loadU64 ptr off else pure 0

@[noinline] private def prepareBallot (sys payer target program config : Ptr)
    (back : Bool) : SolanaM Bool := do
  let w ← stackAlloc 152
  ballotPda w program (AccountView.keyPtr config) (AccountView.keyPtr payer) (AccountView.keyPtr target)
  if (← AccountView.dataLen target) == 0 then
    SolanaM.require back wrongVote
    allocateGenesis sys payer target program 120 (by decide) (w+136)
    return true
  else
    return false

open LeanSVM.AccountView in
@[inline, dsl_unroll] private def currentVote (p : Query.Cursor (Fin count))
    (fresh back : Bool) : SolanaM Unit := do
  let nonce ← readVoteArg p.ix.ptr 2 (p.ix.len != 2)
  let expected ← readVoteArg p.ix.ptr 10 back
  -- Reuse the pre-allocation cursor. Re-parsing after a successful System
  -- allocation would skip 120 extra bytes and misread the remaining slots.
  (castBallot fresh back nonce expected).run getClockSlot p
  let live ← (pubkeyFieldNonZero (l := 2) ballot 40).run p
  lockCurrent (p.slot cfg) (p.slot pool) (p.slot position) (p.slot voter) (p.slot subledger)
    (if live then 1 else 0)

open LeanSVM.AccountView in
@[inline, dsl_unroll] private def runVote (p : Query.Cursor (Fin count)) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= 2) wrongVote
  let action ← loadU8 p.ix.ptr 1
  let back := action == 1
  SolanaM.require ((back && p.ix.len == 18) ||
    (action == 2 && (p.ix.len == 2 || p.ix.len == 10))) wrongVote
  -- A first backing can invoke System before the typed ballot handler.
  SolanaM.require (← isSigner (p.slot voter)) Err.missingRequiredSignature
  let n ← AccountView.dataLen (p.slot cfg)
  positionPda (keyPtr (p.slot subledger)) (keyPtr (p.slot pool)) (keyPtr (p.slot voter))
    (keyPtr (p.slot position))
  let legacy := n == 232 || n == 240 || n == 248
  SolanaM.require (!legacy || p.ix.len == 2) wrongVote
  if back && (← AccountView.dataLen (p.slot ballot)) == 0 then
    let expected ← loadU64 p.ix.ptr 10
    (beforeAllocation expected).run getClockSlot p
  let fresh ← prepareBallot (p.slot sysProg) (p.slot voter) (p.slot ballot) p.pid (p.slot cfg) back
  if legacy then
    let short := n == 232
    let byPool ← legacySigner p.pid (p.slot cfg) short
    -- Rust unlocks before clearing. Keep the DSL read and emitTargets
    -- steps on either side of the CPI rather than using Handler.after.
    if short then
      (legacyBallot true).toUpdateN.read.run p
    else
      (legacyBallot false).toUpdateN.read.run p
    if byPool then
      unlockPool (p.slot cfg) (p.slot pool) (p.slot position) (p.slot voter) (p.slot subledger)
    else
      unlockCoin (p.slot cfg) (p.slot pool) (p.slot position) (p.slot voter) (p.slot subledger)
    let h := legacyBallot short
    emitTargets 1 h.targets (fun i => h.fields i () 0 ()) p (h.event () 0 ()).emit
  else
    currentVote p fresh back

def vote (input : Ptr) : SolanaM Unit :=
  unroll_entry [pubkeyFieldNonZero, readKey, argByteAt, putPubkey]
    (withGenesisAccounts 8 input fun p => runVote p)

end DecisionGov.GenesisVote
