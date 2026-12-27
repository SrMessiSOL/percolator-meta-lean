import DecisionGov.PoolFlow

/-!
subledger/src/lib.rs at d1a147c, insurance deposits, exits and custody transfers.
Like PoolFlow, this returns an atomic success plan. The caller supplies the
engine layout and Solana account, executable, PDA and clock facts. AccountWire
checks the supplied market bytes. The receiving programs still validate and
execute their instructions, including Genesis election finality and retirement,
TWAP authorization, controller settlement and token movements.
-/
set_option autoImplicit false
namespace DecisionGov.PoolExit
open SubledgerWire MetaWire
open PoolFlow (Info Call Plan Meta)

structure Runtime where
  env : PoolFlow.Env
  executable : Nat → Bool
  slots : AccountWire.Slots
  insurance : AccountWire.InsuranceOffsets
  sides : Accounting.Domains AccountWire.SideOffsets
  mode : Nat
  capital : Nat
  portfolios : Nat

def twapProgram := 0xa73eb73d03bb2ed80f6bb21c23b87b583d32639f8570930c77d1e606
def controllerProgram := 0xfa00ec1ce72ccdf21363e6423604004cca438108d8f64c3d026242a3ec53342b

private def ro (x : Info) : Meta := ⟨x.key,false,false⟩
private def sig (x : Info) : Meta := ⟨x.key,true,false⟩
private def wr (x : Info) : Meta := ⟨x.key,false,true⟩

private def bound (r : Runtime) (a slab perc : Info) : Option (Pool × List ByteArray) := do
  guard (a.owner == r.env.program)
  let p ← Pool.deserialize a.data
  guard (p.isInsurance && p.marketSlab == slab.key && p.percolatorProgram == perc.key)
  let v ← validatePoolPda r.env.find r.env.program a.toAccount p
  return (p,(PoolSeedBytes.new p).signerSeeds p v)

/-- Tag 8 forwards the actual Squads signer bit. The TWAP program determines
    whether this is a first grant or a recovery of a previous binding. -/
def processHandoffToTwap (r : Runtime) (accounts : List Info) (ix : ByteArray) : Option Plan := do
  let [squads,a,config,authority,slab,perc,twap] := accounts | none
  guard (ix == le 8 1 && twap.key == twapProgram && r.executable twap.key)
  let (p,seeds) ← bound r a slab perc
  guard ((p.policy != 1 || p.ownerClaimsCleared) && config.writable && slab.writable)
  let metas := [⟨squads.key,squads.signer,false⟩,sig a,wr config,ro authority,wr slab,ro perc]
  let data := le 15 1 ++ le p.outstandingPrincipal 16
  return {calls := [⟨twap.key,metas,data,seeds⟩]}

/-- Tag 9 binds the market and domain. Historical asset IDs are seed
    material, even when the controller instruction always routes asset 0. -/
def processReturnResolvedAsset0Backing (r : Runtime) (accounts : List Info) (ix : ByteArray) :
    Option Plan := do
  let [a,gov,ctrl,slab,dest,transit,vault,authority,l,s,perc,controller,token] := accounts | none
  guard (ix == le 9 1 && controller.key == controllerProgram && r.executable controller.key &&
    token.key == splToken)
  let (p,seeds) ← bound r a slab perc
  guard (p.domain == 0 && [slab,dest,transit,vault,l,s].all (·.writable))
  let metas := [ro gov,ro ctrl,sig a,wr slab,wr dest,wr transit,wr vault,ro authority,wr l,wr s,
    ro perc,ro token]
  return {calls := [⟨controller.key,metas,le 7 1,seeds⟩]}

-- The Rust holding check uses SPL Account::unpack directly. Ownership by the
-- token program is enforced by the callee on transfer, not by this unpack.
private def validHolding (d : ByteArray) (mint pool : Nat) : Bool :=
  d.size == 165 && word d 0 32 == some mint && word d 32 32 == some pool &&
    [72,109,129].all (fun i => (word d i 4).any (fun n => decide (n ≤ 1))) &&
    (word d 108 1).any (fun n => n == 1 || n == 2)

private def retireBallot (r : Runtime) (a x owner dst slab : Info) (p : Pool)
    (seeds : List ByteArray) (extra : List Info) : Option Call := do
  let [config,ballot,proposal,genesis] := extra | none
  guard (272 ≤ a.data.size ∧ 120 ≤ x.data.size)
  guard (p.domain == 0 && p.voteAuthority == config.key && genesis.key == genesisVote &&
    r.executable genesis.key && config.writable && ballot.writable && proposal.writable)
  guard (word dst.data 72 4 == some 0 && word dst.data 129 4 == some 0)
  guard (← (AccountWire.marketIsResolvedAndEmpty slab.data r.mode r.capital r.portfolios).toOption)
  return ⟨genesis.key,[sig a,wr config,ro owner,wr ballot,wr proposal],le 7 1,seeds⟩

private def venue (r : Runtime) (slab : Info) (pool : Nat) :
    Option (Nat × Subledger.Venue) := do
  let balance ← (AccountWire.readAssetInsuranceBalance slab.data r.slots 0 r.insurance).toOption
  let amount := min balance.remaining Subledger.max64
  let live ← (AccountWire.marketIsLive slab.data r.mode).toOption
  if !live then return (amount,.resolved)
  let exposed ← (AccountWire.assetHasPositionOrLossState slab.data r.slots 0 r.sides).toOption
  let controls := (AccountWire.readAssetInsuranceAuthority slab.data r.slots 0).toOption == some pool
  return (amount,.live balance exposed controls)

structure Settlement where
  pool : Pool
  pos : Position
  owed : Nat
  route : Accounting.InsuranceWithdrawalPlan

private def priced (p : Pool) (balance outstanding : Nat) :=
  if p.policy == 0 then min balance outstanding else balance

private def priceExit (p : Pool) (q : Position) (shareLayout current : Bool)
    (balance amount retired offset : Nat) : Option Nat := do
  if !current then return 0
  if !shareLayout then
    let policy := if p.policy == 0 then Insurance.Policy.principal else .withSurplus
    return ← Subledger.payout policy balance p.outstandingPrincipal amount
  if p.policy == 0 then
    if q.shares == 0 then return 0
    guard (p.totalShares != 0)
  let gross ← PoolMath.redeemSharesWithVirtualOffset retired
    (priced p balance p.outstandingPrincipal) p.totalShares offset
  return if p.policy == 0 then min amount gross else gross

/-- Arithmetic portion of process_insurance_withdraw_impl. The current
    generation, payout and pool burn are independent of the telemetry counter. -/
def settle (p : Pool) (q : Position) (amount balance now : Nat) (v : Subledger.Venue)
    (shareLayout terminal : Bool) : Option Settlement := do
  guard (0 < amount ∧ amount ≤ q.principal ∧ amount ≤ p.outstandingPrincipal ∧
    balance ≤ Subledger.max64 ∧ now ≤ Subledger.max64)
  guard (!terminal || amount == q.principal)
  let (q,current) ← if shareLayout then do
    let (moved,active) ← Subledger.movePositionToCurrentShareGeneration
      ⟨q.shareGeneration,q.shares⟩ p.shareGeneration
    pure ({q with shareGeneration := moved.generation, shares := moved.shares},active)
  else some (q,true)
  let offset ← Subledger.insuranceVirtualShares p.shareGeneration
  let retired ← if !shareLayout || !current then some 0
    else if amount == q.principal then some q.shares
    else Subledger.wideMulDivFloor q.shares amount q.principal
  let owed ← priceExit p q shareLayout current balance amount retired offset
  guard (owed ≤ balance ∧ retired ≤ q.shares)
  let route ← Subledger.routeWithdrawal v amount owed
  let outstanding := p.outstandingPrincipal - amount
  let after := priced p (balance - owed) outstanding
  let before := priced p balance p.outstandingPrincipal
  let burned ← if retired == 0 then some 0 else
    PoolMath.rateSafePoolShareBurnWithVirtualOffset retired before after p.totalShares offset
  let total ← PoolMath.poolTotalSharesAfterExit p.policy outstanding after p.totalShares burned
  let generation ← if outstanding == 0 then do
    let (reset,_) ← Subledger.shareGenerationParts p.shareGeneration
    Subledger.encodeShareGeneration reset 0
  else some p.shareGeneration
  let pool := {p with
    outstandingPrincipal := outstanding, totalShares := total, shareGeneration := generation}
  let pos := {q with
    principal := q.principal - amount, shares := q.shares - retired
    withdrawnAmount := if terminal then amount else min Subledger.max64 (q.withdrawnAmount + owed)
    withdrawn := q.principal == amount }
  let pos := if terminal then {pos with
    voteLocked := false, terminalReturned := true
    terminalReturnSlot := some (Subledger.terminalReturnSlot now), shareGeneration := 0}
    else pos
  return ⟨pool,pos,owed,route⟩

private def pay (a slab holding vault authority perc token dst : Info)
    (seeds : List ByteArray) (s : Settlement) : Option (List Call) := do
  if s.owed == 0 then return []
  guard ([slab,holding,vault,dst].all (·.writable))
  let common := [sig a,wr slab,wr holding,wr vault]
  let pull : Call := ⟨perc.key,common ++ [ro authority,ro token],le 57 3 ++ le s.route.gross 16,seeds⟩
  let mut calls := [pull]
  for (domain,amount) in [(0,s.route.redeposit.long),(1,s.route.redeposit.short)] do
    if amount != 0 then
      let data := le 56 1 ++ le domain 2 ++ le amount 16
      calls := calls ++ [⟨perc.key,common ++ [ro token],data,seeds⟩]
  return calls ++ [⟨token.key,[wr holding,wr dst,sig a],le 3 1 ++ le s.owed 8,seeds⟩]

/-- Internal payload has no tag. The terminal instruction consumes exactly
    fourteen accounts. Ordinary exits consume the leading ten accounts. -/
def processInsuranceWithdrawImpl (r : Runtime) (accounts : List Info) (data : ByteArray)
    (terminal : Bool) : Option Plan := do
  let owner :: a :: x :: dst :: holding :: slab :: vault :: authority :: perc :: token :: tail :=
    accounts | none
  guard (token.key == splToken && a.writable && x.writable && x.owner == r.env.program)
  let (p,seeds) ← bound r a slab perc
  let q ← Position.deserialize x.data
  guard (vault.key == p.vault && percVaultAuthority r.env.find slab.key perc.key == some authority.key)
  guard ((AccountWire.readAssetInsuranceOperator slab.data r.slots 0).toOption == some a.key)
  guard (validHolding holding.data p.mint a.key)
  guard (!q.withdrawn && q.owner == owner.key && q.pool == a.key)
  guard ((← r.env.find r.env.program (positionSeeds a.key owner.key)).1 == x.key)
  guard (validateOwnerTokenDestination dst.toAccount owner.key p.mint)
  let (amount,pre) ← if terminal then do
    guard (data.size == 0)
    let c ← retireBallot r a x owner dst slab p seeds tail
    pure (q.principal,[c])
  else do
    guard (owner.signer && !q.voteLocked && data.size == 8)
    pure (← word data 0 8,[])
  let layout := decide (208 ≤ a.data.size)
  guard (!layout || decide (120 ≤ x.data.size))
  let (balance,v) ← venue r slab a.key
  let s ← settle p q amount balance r.env.slot.toNat v layout terminal
  let calls ← pay a slab holding vault authority perc token dst seeds s
  let pool := {a.toAccount with data := ← s.pool.serialize a.data}
  let pos := {x.toAccount with data := ← s.pos.serialize x.data}
  return ⟨pre ++ calls,[pool,pos]⟩

def processInsuranceWithdraw (r : Runtime) (accounts : List Info) (ix : ByteArray) : Option Plan := do
  let (5,data) ← readU8 ix | none
  processInsuranceWithdrawImpl r accounts data false

def processInsuranceWithdrawFull (r : Runtime) (accounts : List Info) (ix : ByteArray) :
    Option Plan := do
  let (13,data) ← readU8 ix | none
  let x ← accounts[2]?
  guard (x.owner == r.env.program)
  let q ← Position.deserialize x.data
  guard (requireFullExitSnapshot data q)
  processInsuranceWithdrawImpl r accounts (le q.principal 8) false

def processReturnFinalizedPosition (r : Runtime) (accounts : List Info) (ix : ByteArray) :
    Option Plan := do
  let (12,data) ← readU8 ix | none
  processInsuranceWithdrawImpl r accounts data true

private def entryPosition (r : Runtime) (a x owner system : Info) (generation : Nat) :
    Option (Position × List Call) := do
  let base := positionSeeds a.key owner.key
  let (key,bump) ← r.env.find r.env.program base
  guard (x.key = key ∧ bump < 256)
  if x.data.size != 0 then
    guard (x.owner = r.env.program ∧ 120 ≤ x.data.size)
    let q ← Position.deserialize x.data
    guard (q.owner == owner.key && q.pool == a.key && !q.withdrawn)
    return (q,[])
  let rent := r.env.rent 120
  guard (system.key == 0 && (owner.writable || decide (rent ≤ x.lamports)))
  let ops ← createPdaRobust r.env.program 120 x.lamports.toNat rent.toNat (x.owner == 0) true
  let seeds := base ++ [le bump 1]
  let sw := fun (i : Info) => (⟨i.key,true,true⟩ : Meta)
  let call : LegacyDistribution.SystemOp → Call
    | .transfer n => ⟨0,[sw owner,wr x],le 2 4 ++ le n 8,[]⟩
    | .allocate size => ⟨0,[sw x],le 8 4 ++ le size 8,seeds⟩
    | .assign program => ⟨0,[sw x],le 1 4 ++ le program 32,seeds⟩
  return ({pool := a.key, owner := owner.key, shareGeneration := generation},ops.map call)

/-- Tag 4 prices shares before the owner transfer, then credits the live
    insurance domains. Token spend and top-up authority are checked by the
    respective callees. Existing positions retain their vote-lock bit. -/
def processInsuranceDeposit (r : Runtime) (accounts : List Info) (ix : ByteArray) :
    Option Plan := do
  let owner :: a :: x :: src :: holding :: slab :: vault :: perc :: token :: system :: _ :=
    accounts | none
  let (4,data) ← readU8 ix | none
  let (amount,rest) ← readU64 data
  guard (amount != 0 && rest.size == 0 && owner.signer && token.key == splToken)
  let (p,seeds) ← bound r a slab perc
  let now := r.env.slot.toNat
  guard (272 ≤ a.data.size ∧ p.depositStartSlot ≤ now ∧ now < p.depositDeadlineSlot)
  guard (p.vault == vault.key && validHolding holding.data p.mint a.key)
  guard ([a,x,src,holding,slab,vault].all (·.writable))
  let b ← (AccountWire.readAssetInsuranceBalance slab.data r.slots 0 r.insurance).toOption
  let before := priced p (min b.remaining Subledger.max64) p.outstandingPrincipal
  let reset ← Subledger.beginFullyImpairedRecapitalization ⟨p.shareGeneration,p.totalShares⟩
    p.outstandingPrincipal before
  let (supply,minted,offset) ← Subledger.mintInsuranceSharesWithCapacity reset amount before
  guard (PoolMath.requireBoundedShareRoundingWithVirtualOffset amount minted supply.shares before offset)
  let domains := Subledger.insuranceDepositDomainDelta (Subledger.insuranceDomainBalances b) amount
  let (q,initial) ← entryPosition r a x owner system supply.generation
  let (current,_) ← Subledger.movePositionToCurrentShareGeneration
    ⟨q.shareGeneration,q.shares⟩ supply.generation
  let transfer : Call := ⟨token.key,[wr src,wr holding,sig owner],le 3 1 ++ le amount 8,[]⟩
  let mut calls := initial ++ [transfer]
  for (domain,credit) in [(0,domains.long),(1,domains.short)] do
    if credit != 0 then
      let payload := le 56 1 ++ le domain 2 ++ le credit 16
      calls := calls ++ [⟨perc.key,[sig a,wr slab,wr holding,wr vault,ro token],payload,seeds⟩]
  let pool := {p with
    outstandingPrincipal := p.outstandingPrincipal + amount
    totalShares := supply.shares + minted, shareGeneration := supply.generation}
  let pos := {q with
    principal := q.principal + amount, startSlot := now
    shares := current.shares + minted, shareGeneration := current.generation}
  -- Both serializers reject out-of-range additions, preserving atomicity.
  let poolBytes ← pool.serialize a.data
  let posBytes ← pos.serialize (if x.data.size == 0 then le 0 120 else x.data)
  return ⟨calls,[⟨a.key,r.env.program,poolBytes⟩,⟨x.key,r.env.program,posBytes⟩]⟩

/-- All fourteen original tags. PoolFlow handles 0–3, 6–7 and 10–11. -/
def processInstruction (r : Runtime) (accounts : List Info) (ix : ByteArray) : Option Plan := do
  match ← word ix 0 1 with
  | 4 => processInsuranceDeposit r accounts ix
  | 5 => processInsuranceWithdraw r accounts ix
  | 8 => processHandoffToTwap r accounts ix
  | 9 => processReturnResolvedAsset0Backing r accounts ix
  | 12 => processReturnFinalizedPosition r accounts ix
  | 13 => processInsuranceWithdrawFull r accounts ix
  | _ => PoolFlow.processInstruction r.env accounts ix

end DecisionGov.PoolExit
