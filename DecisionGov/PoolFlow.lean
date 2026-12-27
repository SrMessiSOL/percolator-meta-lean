import DecisionGov.PoolMath
import DecisionGov.SubledgerWire

/-!
Original subledger/src/lib.rs, percolator-meta d1a147c. A successful plan
projects the ordered CPIs and subsequent writes of program-owned accounts.
Account metadata, clock, rent and canonical PDA answers come from the caller.
The runtime remains responsible for alias consistency, cross-program privilege
checks, token authorization and balances, and atomic execution. A planned
transfer never implies that the callee has actually transferred funds.
-/
set_option autoImplicit false
namespace DecisionGov.PoolFlow
open MetaWire SubledgerWire

structure Info extends Account where
  signer : Bool := false
  writable : Bool := false
  lamports : UInt64 := 0

structure Env where
  program : Nat
  find : FindPda
  slot : UInt64
  rent : Nat → UInt64

structure Meta where
  key : Nat
  signer : Bool
  writable : Bool
  deriving BEq

structure Call where
  program : Nat
  metas : List Meta
  data : ByteArray
  /-- Empty for ordinary invoke, one full seed list for invoke_signed. -/
  seeds : List ByteArray := []
  deriving BEq

structure Plan where
  calls : List Call := []
  writes : List Account := []
  deriving BEq

private def sig (k : Nat) : Meta := ⟨k,true,false⟩
private def sw (k : Nat) : Meta := ⟨k,true,true⟩
private def wr (k : Nat) : Meta := ⟨k,false,true⟩

private def systemCall (payer target : Nat) (seeds : List ByteArray) :
    LegacyDistribution.SystemOp → Call
  | .transfer amount => ⟨0,[sw payer,wr target],le 2 4 ++ le amount 8,[]⟩
  | .allocate size => ⟨0,[sw target],le 8 4 ++ le size 8,seeds⟩
  | .assign program => ⟨0,[sw target],le 1 4 ++ le program 32,seeds⟩

private def create (e : Env) (payer target system : Info) (size : Nat) (seeds : List ByteArray) :
    Option (List Call) := do
  let rent := e.rent size
  guard (target.writable && system.key == 0 && (payer.writable || decide (rent ≤ target.lamports)))
  let ops ← createPdaRobust e.program size target.lamports.toNat rent.toNat
    (target.owner == 0) (target.data.size == 0)
  return ops.map (systemCall payer.key target.key seeds)

private def transfer (src dst authority amount : Nat) (seeds : List ByteArray) : Call :=
  ⟨splToken,[wr src,wr dst,sig authority],le 3 1 ++ le amount 8,seeds⟩

private def writeBoth (e : Env) (a b : Info) (p : Pool) (q : Position) (calls : List Call) :
    Option Plan := do
  guard (a.writable && b.writable)
  let poolBytes ← p.serialize a.data
  let posBytes ← q.serialize (if b.data.size == 0 then le 0 120 else b.data)
  return {calls, writes := [⟨a.key,e.program,poolBytes⟩,⟨b.key,e.program,posBytes⟩]}

private def depositPosition (e : Env) (owner a b system : Info) (p : Pool) :
    Option (Position × List Call) := do
  let seeds := positionSeeds a.key owner.key
  let (key,bump) ← e.find e.program seeds
  guard (b.key = key ∧ bump < 256)
  if b.data.size == 0 then
    let calls ← create e owner b system 120 (seeds ++ [le bump 1])
    return ({pool := a.key, owner := owner.key, shareGeneration := p.shareGeneration},calls)
  guard (b.owner = e.program ∧ 120 ≤ b.data.size)
  let q ← Position.deserialize b.data
  guard (q.owner == owner.key && q.pool == a.key && !q.withdrawn)
  return (q,[])

/-- Tag 1. Only the position PDA is derived here. SPL validates the
    owner-signed source, including possible delegate authority, in transfer. -/
def processDeposit (e : Env) (accounts : List Info) (ix : ByteArray) : Option Plan := do
  let owner :: a :: b :: source :: vault :: token :: system :: _ := accounts | none
  let (1,rest) ← readU8 ix | none
  let (amount,tail) ← readU64 rest
  guard (0 < amount ∧ tail.size = 0)
  guard (owner.signer && token.key == splToken && a.owner == e.program)
  let p ← Pool.deserialize a.data
  guard (!p.isInsurance && decide (208 ≤ a.data.size) && vault.key == p.vault)
  let (q,calls) ← depositPosition e owner a b system p
  let minted ← if p.policy == 1 then do
    let before ← tokenBalance vault.toAccount
    let s ← PoolMath.mintShares amount p.totalShares before
    guard (PoolMath.requireBoundedShareRounding amount s p.totalShares before)
    pure s
  else some 0
  guard (source.writable && vault.writable)
  let pull := transfer source.key vault.key owner.key amount []
  -- Serialization checks u64 principal and u128 share additions without truncation.
  let next := {p with outstandingPrincipal := p.outstandingPrincipal + amount,
                      totalShares := p.totalShares + minted}
  let pos := {q with principal := q.principal + amount, shares := q.shares + minted,
                     startSlot := e.slot.toNat}
  writeBoth e a b next pos (calls ++ [pull])

private def priceExit (p : Pool) (q : Position) (balance : Nat) (shareLayout : Bool) :
    Option (Nat × Nat) := do
  if p.policy == 1 && shareLayout then
    return (← PoolMath.redeemShares q.shares balance p.totalShares,q.shares)
  let policy := if p.policy == 0 then Insurance.Policy.principal else .withSurplus
  return (← Subledger.payout policy balance p.outstandingPrincipal q.principal,0)

/-- Tag 2. The historical pool schema authenticates the signer. A zero
    payout still retires the position. Rust retains principal and startSlot. -/
def processWithdraw (e : Env) (accounts : List Info) (ix : ByteArray) : Option Plan := do
  let owner :: a :: b :: destination :: vault :: token :: _ := accounts | none
  let (2,payload) ← readU8 ix | none
  guard (owner.signer && token.key == splToken && a.owner == e.program && b.owner == e.program)
  let p ← Pool.deserialize a.data
  let q ← Position.deserialize b.data
  guard (!p.isInsurance && requireFullExitSnapshot payload q)
  let version ← validatePoolPda e.find e.program a.toAccount p
  guard (vault.key == p.vault && q.owner == owner.key && q.pool == a.key && !q.withdrawn)
  guard (0 < q.principal ∧ q.principal ≤ p.outstandingPrincipal)
  guard (validateOwnerTokenDestination destination.toAccount owner.key p.mint)
  let before ← tokenBalance vault.toAccount
  let shareLayout := decide (208 ≤ a.data.size)
  guard (!shareLayout || decide (120 ≤ b.data.size))
  let (paid,retired) ← priceExit p q before shareLayout
  guard (paid ≤ before)
  let outstanding := p.outstandingPrincipal - q.principal
  let after := before - paid
  let burned ← if retired == 0 then some 0 else
    PoolMath.rateSafePoolShareBurn retired before after p.totalShares
  let calls ← if paid == 0 then some [] else do
    guard (vault.writable && destination.writable)
    let seeds := (PoolSeedBytes.new p).signerSeeds p version
    pure [transfer vault.key destination.key a.key paid seeds]
  let total ← PoolMath.poolTotalSharesAfterExit p.policy outstanding after p.totalShares burned
  let next := {p with outstandingPrincipal := outstanding, totalShares := total}
  let pos := {q with shares := 0, withdrawn := true, withdrawnAmount := paid}
  writeBoth e a b next pos calls

private def initialized (e : Env) (payer target system : Info) (pool : Account) : Option Plan := do
  let seeds ← invokeSignedForPool e.find e.program pool
  let calls ← create e payer target system 272 seeds
  return {calls,writes := [pool]}

private def signerKey (a : Info) : Option Nat := if a.signer then some a.key else none

/-- Only tags 0, 1, 2, 3, 6, 7, 10 and 11 are implemented here. None
    represents an unsupported instruction or a rejected plan. As in Rust,
    only the two principal assertions require an exact account count. -/
def processInstruction (e : Env) (accounts : List Info) (ix : ByteArray) : Option Plan := do
  let tag ← word ix 0 1
  match tag, accounts with
  | 0, payer :: mint :: pool :: vault :: sys :: _ =>
    let a : InitAccounts := ⟨payer.signer,mint.key,pool.toAccount,vault.toAccount,sys.key⟩
    initialized e payer pool sys (← processInitPool e.find e.program a ix)
  | 1, _ => processDeposit e accounts ix
  | 2, _ => processWithdraw e accounts ix
  | 3, payer :: mint :: pool :: vault :: slab :: perc :: sys :: vote :: coin :: _ =>
    let a : InitAccounts := ⟨payer.signer,mint.key,pool.toAccount,vault.toAccount,sys.key⟩
    let out ← processInitInsurancePool e.find e.program e.slot.toNat a slab.key perc.key
      vote.key coin.key ix
    initialized e payer pool sys out
  | 6, authority :: pool :: pos :: owner :: _ =>
    guard pos.writable
    let out ← processSetVoteLock e.program (signerKey authority) (signerKey owner)
      pool.toAccount pos.toAccount ix
    return {writes := [out]}
  | 7, admin :: pool :: slab :: perc :: _ =>
    guard slab.writable
    let payloads ← processAcceptOperator e.find e.program admin.signer pool.toAccount slab.key perc.key ix
    let seeds ← invokeSignedForPool e.find e.program pool.toAccount
    let metas := [sig admin.key,sig pool.key,wr slab.key]
    return {calls := payloads.map fun data => ⟨perc.key,metas,data,seeds⟩}
  | 10, _ =>
    guard (processAssertNoPrincipal e.find e.program (accounts.map Info.toAccount) ix)
    return {}
  | 11, _ =>
    guard (processAssertPrincipal e.find e.program (accounts.map Info.toAccount) ix)
    return {}
  | _, _ => none

end DecisionGov.PoolFlow
