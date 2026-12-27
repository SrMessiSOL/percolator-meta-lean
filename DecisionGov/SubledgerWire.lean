import DecisionGov.Subledger
import DecisionGov.AccountWire
import DecisionGov.LegacyDistribution

/-!
Original subledger/src/lib.rs at aeyakovenko/percolator-meta
d1a147cc36d3302fc2115d77a8adae7b4fa87241. Integer public keys are the
little-endian interpretation of their 32 bytes. Serializers write into
existing buffers, retain each deployed length and preserve extension bytes.
An absent result rejects the operation. Address derivation, signature and
clock verification, writable privileges and CPI execution are external.
-/
set_option autoImplicit false
namespace DecisionGov.SubledgerWire
open MetaWire

def supportedPoolSize (n : Nat) : Bool :=
  [96,160,192,208,216,240,256,264].contains n || decide (272 ≤ n)

def supportedPositionSize (n : Nat) : Bool := n == 96 || n == 104 || decide (120 ≤ n)

structure Pool where
  mint : Nat
  assetId : Nat
  vault : Nat
  outstandingPrincipal : Nat := 0
  policy : Nat
  domain : Nat
  bump : Nat
  shareGeneration : Nat := 0
  marketSlab : Nat := 0
  percolatorProgram : Nat := 0
  voteAuthority : Nat := 0
  totalShares : Nat := 0
  coinMint : Nat := 0
  depositDeadlineSlot : Nat := Subledger.max64
  depositWindowSlots : Nat := Subledger.max64
  depositStartSlot : Nat := 0
  bootstrapDelaySlots : Nat := 0
  deriving Repr, BEq

def Pool.isInsurance (p : Pool) : Bool := p.percolatorProgram != 0

def Pool.ownerClaimsCleared (p : Pool) : Bool :=
  p.outstandingPrincipal == 0 && (p.policy == 1 || (p.policy == 0 && p.totalShares == 0))

private def field (d : ByteArray) (size off width : Nat) (fallback : Nat := 0) : Option Nat :=
  if d.size < size then some fallback else word d off width

def Pool.deserialize (d : ByteArray) : Option Pool := do
  guard (supportedPoolSize d.size && d.extract 0 8 == "SUBPOOL1".toUTF8)
  let policy ← word d 88 1
  let domain ← word d 90 1
  guard (policy ≤ 1 ∧ domain ≤ 1)
  let deadline ← if d.size == 216 then word d 208 8 else field d 256 240 8 Subledger.max64
  return {
    mint := ← word d 8 32
    assetId := ← word d 40 8
    vault := ← word d 48 32
    outstandingPrincipal := ← word d 80 8
    policy, domain
    bump := ← word d 89 1
    shareGeneration := ← field d 208 91 5
    marketSlab := ← field d 160 96 32
    percolatorProgram := ← field d 160 128 32
    voteAuthority := ← field d 192 160 32
    totalShares := ← field d 208 192 16
    coinMint := ← field d 240 208 32
    depositDeadlineSlot := deadline
    depositWindowSlots := ← field d 256 248 8 Subledger.max64
    depositStartSlot := ← field d 264 256 8
    bootstrapDelaySlots := ← field d 272 264 8 }

private def encode (n width : Nat) : Option ByteArray := do
  guard (n < 256^width)
  return le n width

def Pool.serialize (p : Pool) (d : ByteArray) : Option ByteArray := do
  guard (supportedPoolSize d.size)
  let mut out := "SUBPOOL1".toUTF8
  for (n,w) in [(p.mint,32), (p.assetId,8), (p.vault,32), (p.outstandingPrincipal,8),
                (p.policy,1), (p.bump,1), (p.domain,1)] do
    out := out ++ (← encode n w)
  out := out ++ (← encode (if d.size ≥ 208 then p.shareGeneration else 0) 5)
  if d.size ≥ 160 then
    out := out ++ (← encode p.marketSlab 32) ++ (← encode p.percolatorProgram 32)
  if d.size ≥ 192 then out := out ++ (← encode p.voteAuthority 32)
  if d.size ≥ 208 then out := out ++ (← encode p.totalShares 16)
  if d.size == 216 then out := out ++ (← encode p.depositDeadlineSlot 8)
  if d.size ≥ 240 then out := out ++ (← encode p.coinMint 32)
  if d.size ≥ 256 then
    out := out ++ (← encode p.depositDeadlineSlot 8) ++ (← encode p.depositWindowSlots 8)
  if d.size ≥ 264 then out := out ++ (← encode p.depositStartSlot 8)
  if d.size ≥ 272 then out := out ++ (← encode p.bootstrapDelaySlots 8)
  return out ++ d.extract out.size d.size

structure Position where
  pool : Nat
  owner : Nat
  principal : Nat := 0
  withdrawnAmount : Nat := 0
  withdrawn : Bool := false
  startSlot : Nat := 0
  voteLocked : Bool := false
  terminalReturned : Bool := false
  terminalReturnSlot : Option Nat := none
  shareGeneration : Nat := 0
  shares : Nat := 0
  deriving Repr, BEq

def Position.deserialize (d : ByteArray) : Option Position := do
  guard (supportedPositionSize d.size && d.extract 0 8 == "SUBPOS01".toUTF8)
  let withdrawn ← word d 88 1
  let locked ← field d 104 97 1
  let terminal ← field d 120 98 1
  guard (withdrawn ≤ 1 ∧ locked ≤ 1 ∧ terminal ≤ 1)
  let principal ← word d 72 8
  let encoded := if d.size ≥ 120 then (d.extract 99 104).data.toList else List.replicate 5 0
  let value ← Subledger.decodePositionField encoded (terminal == 1) (withdrawn == 1) principal
  return {
    pool := ← word d 8 32
    owner := ← word d 40 32
    principal
    withdrawnAmount := ← word d 80 8
    withdrawn := withdrawn == 1
    startSlot := ← field d 104 89 8
    voteLocked := locked == 1
    terminalReturned := terminal == 1
    terminalReturnSlot := match value with | .terminal t => t | _ => none
    shareGeneration := match value with | .generation n => n | _ => 0
    shares := ← field d 120 104 16 }

def Position.serialize (p : Position) (d : ByteArray) : Option ByteArray := do
  guard (supportedPositionSize d.size)
  let mut out := "SUBPOS01".toUTF8 ++ (← encode p.pool 32) ++ (← encode p.owner 32)
  out := out ++ (← encode p.principal 8) ++ (← encode p.withdrawnAmount 8)
  out := out.push p.withdrawn.toUInt8
  if d.size == 96 then return out ++ le 0 7
  out := (out ++ (← encode p.startSlot 8)).push p.voteLocked.toUInt8
  if d.size == 104 then return out ++ le 0 6
  guard (p.terminalReturned || p.terminalReturnSlot.isNone)
  let packed ← Subledger.encodePositionField (if p.terminalReturned then
    .terminal p.terminalReturnSlot else .generation p.shareGeneration)
  out := out.push p.terminalReturned.toUInt8 ++ ByteArray.mk packed.toArray
  return out ++ (← encode p.shares 16) ++ d.extract 120 d.size

/-- A canonical address oracle, indexed by program ID and unbumped seeds.
    The caller supplies the verified result of find_program_address. -/
abbrev FindPda := Nat → List ByteArray → Option (Nat × Nat)

-- Public program IDs from the Rust declarations, decoded little-endian.
def splToken : Nat := 0xa900ff7e85f58c3a91375b5fed85b41cac79ebce46e1cbd993a165d7e1f6dd06
def associatedToken : Nat := 0x59f8e9dbd87b8e048410ffda99135a0b830d8e1429103dbbf189244e8f25978c
def genesisVote : Nat := 0xcbfb166bfeef11c1d61f8d65abdf424dbbcaa68f7994a5e62b700204

def canonicalVaultAddress (find : FindPda) (authority mint : Nat) : Option Nat :=
  (find associatedToken [le authority 32, le splToken 32, le mint 32]).map Prod.fst

def percVaultAuthority (find : FindPda) (slab program : Nat) : Option Nat :=
  (find program ["vault".toUTF8, le slab 32]).map Prod.fst

def positionSeeds (pool owner : Nat) : List ByteArray := subPositionSeeds (le pool 32) (le owner 32)

inductive PoolSeedVersion where
  | base | market | coin | policyDomain | window | start | bootstrap
  deriving BEq, Repr

structure PoolSeedBytes where
  assetId : ByteArray
  policy : ByteArray
  domain : ByteArray
  window : ByteArray
  start : ByteArray
  delay : ByteArray
  bump : ByteArray

def PoolSeedBytes.new (p : Pool) : PoolSeedBytes :=
  ⟨le p.assetId 8, le p.policy 1, le p.domain 1, le p.depositWindowSlots 8,
   le p.depositStartSlot 8, le p.bootstrapDelaySlots 8, le p.bump 1⟩

private def full (b : PoolSeedBytes) (p : Pool) : List ByteArray :=
  ["subledger_pool".toUTF8, le p.mint 32, b.assetId, le p.marketSlab 32,
    le p.percolatorProgram 32, le p.coinMint 32, b.policy, b.domain, b.window, b.start, b.delay]

def poolSeedsFull (p : Pool) := full (.new p) p

private def seedCount : PoolSeedVersion → Nat
  | .base => 3
  | .market => 5
  | .coin => 6
  | .policyDomain => 8
  | .window => 9
  | .start => 10
  | .bootstrap => 11

def PoolSeedBytes.signerSeeds (b : PoolSeedBytes) (p : Pool) (v : PoolSeedVersion) :=
  (full b p).take (seedCount v) ++ [b.bump]

private def candidates : Nat → List PoolSeedVersion
  | 96 | 160 => [.base]
  | 192 => [.base, .market]
  | 208 | 216 => [.market]
  | 240 => [.coin, .policyDomain]
  | 256 => [.window]
  | 264 => [.start]
  | n => if n ≥ 272 then [.bootstrap] else []

def poolSeedVersion (find : FindPda) (program key size : Nat) (p : Pool) :
    Option PoolSeedVersion := do
  guard (key < 2^256 ∧ p.bump < 256)
  let seeds := poolSeedsFull p
  (candidates size).find? fun v => find program (seeds.take (seedCount v)) == some (key, p.bump)

structure Account where
  key : Nat
  owner : Nat
  data : ByteArray
  deriving BEq

def validatePoolPda (find : FindPda) (program : Nat) (account : Account) (p : Pool) :=
  poolSeedVersion find program account.key account.data.size p

/-- Model only the verified seed list that signs the nested instruction. -/
def invokeSignedForPool (find : FindPda) (program : Nat) (account : Account) :
    Option (List ByteArray) := do
  guard (account.owner = program)
  let p ← Pool.deserialize account.data
  let v ← validatePoolPda find program account p
  return (PoolSeedBytes.new p).signerSeeds p v

def readU64 := MetaWire.takeU64

def readU8 (d : ByteArray) : Option (Nat × ByteArray) := do
  return (← word d 0 1, d.extract 1 d.size)

def readAsset0Insurance (d : ByteArray) (layout : AccountWire.Slots)
    (off : AccountWire.InsuranceOffsets) : Option Nat := do
  return min Subledger.max64 (← (AccountWire.readAssetInsuranceRemaining d layout 0 off).toOption)

def createPdaRobust := LegacyDistribution.createPdaRobust

/- SPL Token Account::unpack checks three COption tags and accepts either
   initialized or frozen state. Some instructions require initialized only. -/
private def unpackToken (a : Account) : Option ByteArray := do
  guard (a.owner == splToken && a.data.size == 165)
  for i in [72,109,129] do guard ((← word a.data i 4) ≤ 1)
  let state ← word a.data 108 1
  guard (state == 1 || state == 2)
  return a.data

def tokenBalance (a : Account) : Option Nat := do word (← unpackToken a) 64 8

def validateOwnerTokenDestination (a : Account) (owner mint : Nat) : Bool :=
  (unpackToken a).isSome && word a.data 108 1 == some 1 &&
    word a.data 32 32 == some owner && word a.data 0 32 == some mint

/-- Common inputs to tags 0 and 3. System funding and allocation are modeled
    separately by createPdaRobust. Public key arguments represent 32 bytes. -/
structure InitAccounts where
  payerSigns : Bool
  mint : Nat
  pool : Account
  vault : Account
  system : Nat

private def init (find : FindPda) (program : Nat) (a : InitAccounts) (p : Pool) :
    Option Account := do
  guard (a.payerSigns && a.system == 0 && a.pool.owner == 0 && a.pool.data.size == 0)
  let (address,bump) ← find program (poolSeedsFull p)
  guard (address == a.pool.key)
  let data ← Pool.serialize {p with bump} (le 0 272)
  return ⟨address,program,data⟩

/-- The process* entry points include the original instruction tag. -/
def processInitPool (find : FindPda) (program : Nat) (a : InitAccounts) (ix : ByteArray) :
    Option Account := do
  let (0,rest) ← readU8 ix | none
  let (assetId,rest) ← readU64 rest
  let (policy,rest) ← readU8 rest
  let (domain,rest) ← readU8 rest
  guard (policy ≤ 1 ∧ domain ≤ 1 ∧ rest.size = 0)
  guard (validateOwnerTokenDestination a.vault a.pool.key a.mint)
  for (off,width) in [(72,4),(121,8),(129,4),(109,4)] do
    guard (word a.vault.data off width == some 0)
  init find program a {mint := a.mint, assetId, vault := a.vault.key, policy, domain, bump := 0}

def processInitInsurancePool (find : FindPda) (program now : Nat) (a : InitAccounts)
    (marketSlab percolatorProgram voteAuthority coinMint : Nat) (ix : ByteArray) :
    Option Account := do
  let (3,rest) ← readU8 ix | none
  let (0,rest) ← readU64 rest | none
  let (policy,rest) ← readU8 rest
  guard (policy ≤ 1 ∧ 0 < percolatorProgram)
  let (window,start,delay) ← if rest.size == 0 then some (1512000,0,38880000) else do
    let (window,rest) ← readU64 rest
    let (start,rest) ← readU64 rest
    let (delay,rest) ← readU64 rest
    guard (0 < window ∧ 0 < delay ∧ rest.size = 0)
    pure (window,start,delay)
  let deadline := start + window
  let finish := start + delay
  guard (now < deadline ∧ deadline ≤ finish ∧ finish ≤ Subledger.max64)
  let seeds := governanceSeeds (le coinMint 32) (le a.pool.key 32) delay.toUInt64 start.toUInt64
  guard ((← find genesisVote seeds).1 == voteAuthority)
  let authority ← percVaultAuthority find marketSlab percolatorProgram
  let d ← unpackToken a.vault
  guard (word d 0 32 == some a.mint && word d 32 32 == some authority)
  guard ((← canonicalVaultAddress find authority a.mint) == a.vault.key)
  init find program a {
    mint := a.mint, assetId := 0, vault := a.vault.key, policy, domain := 0, bump := 0
    marketSlab, percolatorProgram, voteAuthority, coinMint
    depositDeadlineSlot := deadline, depositWindowSlots := window
    depositStartSlot := start, bootstrapDelaySlots := delay }

private def insurancePool (find : FindPda) (program : Nat) (a : Account) : Option Pool := do
  guard (a.owner == program)
  let p ← Pool.deserialize a.data
  guard (p.isInsurance && (validatePoolPda find program a p).isSome)
  return p

/-- Only the pool and clock gates of process_insurance_deposit. -/
def insuranceDepositOpen (find : FindPda) (program now : Nat) (a : Account) : Bool :=
  match insurancePool find program a with
  | some p => decide (272 ≤ a.data.size ∧ p.depositStartSlot ≤ now ∧ now < p.depositDeadlineSlot)
  | none => false

/-- Called with the payload after the instruction tag. -/
def requireFullExitSnapshot (payload : ByteArray) (p : Position) : Bool :=
  payload.size == 16 && word payload 0 8 == some p.principal && word payload 8 8 == some p.startSlot

/-- Signer arguments hold the verified signer keys or none. The Rust vote
    instruction binds account owners and stored keys without a PDA recheck.
    A 96-byte legacy position cannot persist the vote bit. -/
def processSetVoteLock (program : Nat) (authority owner : Option Nat) (pool pos : Account)
    (ix : ByteArray) : Option Account := do
  let (6,rest) ← readU8 ix | none
  let (bit,rest) ← readU8 rest
  guard (bit ≤ 1 ∧ rest.size = 0)
  guard (pool.owner == program && pos.owner == program)
  let p ← Pool.deserialize pool.data
  guard (p.isInsurance && p.voteAuthority != 0 && authority == some p.voteAuthority)
  let q ← Position.deserialize pos.data
  guard (q.pool == pool.key && owner == some q.owner)
  let data ← Position.serialize { q with voteLocked := bit == 1 } pos.data
  return {pos with data}

/-- Return the ordered UpdateAssetAuthority payloads for the insurance,
    operator and admin roles. Percolator checks the current admin in the CPI. -/
def processAcceptOperator (find : FindPda) (program : Nat) (adminSigns : Bool) (pool : Account)
    (slab percolator : Nat) (ix : ByteArray) : Option (List ByteArray) := do
  guard (adminSigns && ix == le 7 1)
  let p ← insurancePool find program pool
  guard (slab == p.marketSlab && percolator == p.percolatorProgram)
  return [1,2,0].map fun kind => le 65 1 ++ le 0 2 ++ le kind 1 ++ le pool.key 32

def processAssertNoPrincipal (find : FindPda) (program : Nat) (accounts : List Account)
    (ix : ByteArray) : Bool :=
  match accounts with
  | [a] => ix == le 10 1 && (insurancePool find program a).any Pool.ownerClaimsCleared
  | _ => false

def processAssertPrincipal (find : FindPda) (program : Nat) (accounts : List Account)
    (ix : ByteArray) : Bool :=
  match accounts with
  | [a] => ix == le 11 1 && (insurancePool find program a).any fun p =>
      p.policy == 0 && p.outstandingPrincipal != 0 && (decide (a.data.size < 208) || p.totalShares != 0)
  | _ => false

end DecisionGov.SubledgerWire
