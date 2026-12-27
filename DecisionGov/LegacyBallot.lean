import DecisionGov.LegacyVote

/-!
Original percolator-meta d1a147c genesis-vote/src/lib.rs. Separate from the
compact GenesisEscrow. processInstruction takes the full wire including opcode.
Individual handlers take the body. Ops 0/2/3/4 ignore extra accounts, while
ops 5/6/7 require the exact account count.

Runtime supplies authenticated 32-byte keys, account flags, unique backing
accounts, the clock and canonical PDA derivation. Plans describe account
creation, projected vote-program writes and any signed CPI. A caller must
establish all runtime privileges, rent funding, allocation and assignment,
signer derivation and downstream CPI success before committing any changes.
The projections do not update the Subledger or Distribution themselves.
-/
set_option autoImplicit false
namespace DecisionGov.LegacyBallot
open MetaWire LegacyVote

def distributionProgram : ByteArray :=
  ⟨#[178,133,201,252,128,244,47,114,116,105,248,89,133,7,9,112,
     78,43,119,249,225,188,143,109,50,170,75,17,0,0,0,0]⟩

structure Creation where
  payer : ByteArray
  address : ByteArray
  owner : ByteArray
  bytes : Nat
  signerSeeds : List ByteArray

structure Call where
  program : ByteArray
  accounts : List (ByteArray × Bool × Bool) -- key, signer, writable
  data : ByteArray
  signerSeeds : List ByteArray
  deriving BEq

/-- Expand a validated creation into ordered System instructions using the
runtime's rent schedule and observed balance. Only allocate and assign need
the PDA signature. A prefunded address receives only the shortfall. -/
def createPda (c : Creation) (minimumBalance : Nat → UInt64) (lamports : UInt64) : List Call :=
  let system := le 0 32
  let required := minimumBalance c.bytes
  let fund : List Call := if lamports < required then
    [⟨system,[(c.payer,true,true),(c.address,false,true)],
      le 2 4 ++ le (required-lamports).toNat 8,[]⟩] else []
  let account := [(c.address,true,true)]
  fund ++ [⟨system,account,le 8 4 ++ le c.bytes 8,c.signerSeeds⟩,
           ⟨system,account,le 1 4 ++ c.owner,c.signerSeeds⟩]

structure Plan where
  writes : List Account
  creation : Option Creation := none
  cpi : Option Call := none

def commit (plan : Plan) (runtimeSucceeded : Bool) : List Account :=
  if runtimeSucceeded then plan.writes else []

theorem failed_cpi_rolls_back (plan : Plan) : commit plan false = [] := rfl

private def keyWord (key : ByteArray) : Option Nat := do
  guard (key.size == 32)
  word key 0 32

private def rewrite (a : Account) (k : Layout) (fields : List Nat) : Option Account := do
  guard a.writable
  let d ← serialize k fields
  return { a with data := d ++ a.data.extract (size k) a.data.size }

private def bindCreation (r : Runtime) (payer account system : Account)
    (seeds : List ByteArray) (k : Layout) : Option Creation := do
  let (key,bump) := r.derive r.program seeds
  guard (payer.signer && account.key == key && account.writable && account.data.size == 0)
  guard (system.key == le 0 32 && account.owner == system.key)
  return ⟨payer.key,key,r.program,size k,seeds ++ [⟨#[bump]⟩]⟩

private def signerSeeds (cfg : Account) : List ByteArray :=
  let d := cfg.data
  ["gv_config".toUTF8,d.extract 8 40,d.extract 136 168,d.extract 241 249,
    d.extract 249 257,d.extract 232 233]

/-- Op 0. The vote authority of the collateral pool and the seal authority
of the COIN distribution must both name this schedule-bound config. -/
def initConfig (r : Runtime) (now : UInt64) (accounts : List Account)
    (data : ByteArray := ByteArray.empty) : Option Plan := do
  let payer :: mint :: cfg :: dist :: dc :: sub :: pool :: reserved :: system :: _ := accounts
    | none
  let (delay,start) ← readBootstrapSchedule data
  guard (now.toNat < start + delay && dist.key == distributionProgram)
  let seeds := governanceSeeds mint.key pool.key delay.toUInt64 start.toUInt64
  let create ← bindCreation r payer cfg system seeds .vote
  let bump := (r.derive r.program seeds).2
  guard (dc.owner == dist.key && dc.data.size ≥ 104 && dc.data.extract 0 8 == "DISTCFG1".toUTF8 &&
    dc.data.extract 8 40 == mint.key && dc.data.extract 72 104 == cfg.key)
  guard (pool.owner == sub.key && pool.data.size ≥ 192 && pool.data.extract 0 8 == "SUBPOOL1".toUTF8 &&
    pool.data.extract 160 192 == cfg.key)
  let ids ← [mint.key,dist.key,dc.key,sub.key,pool.key,reserved.key].mapM keyWord
  let fields := ids ++ [0,0,0,bump.toNat,start+delay,delay,start,0,0]
  let next ← rewrite { cfg with owner := r.program } .vote fields
  return { writes := [next], creation := some create }

/-- Op 2. Rust checks the Distribution header prefixes and stores the live
entry count and total. It does not copy or hash individual allocations. -/
def registerProposal (r : Runtime) (accounts : List Account) : Option Plan := do
  let payer :: cfg :: proposal :: dp :: dc :: system :: _ := accounts | none
  guard (cfg.owner == r.program)
  let _ ← deserialize .vote cfg.data
  let dist := cfg.data.extract 40 72
  guard (dc.key == cfg.data.extract 72 104 && dc.owner == dist &&
    dc.data.extract 0 8 == "DISTCFG1".toUTF8)
  let supply ← word dc.data 112 8
  guard (dp.owner == dist && dp.data.extract 0 8 == "DISTPRP1".toUTF8 &&
    dp.data.extract 8 40 == dc.key && dp.data.extract 48 80 == payer.key)
  let count ← word dp.data 84 4
  let total ← word dp.data 88 8
  guard (count > 0 && count == (← word dp.data 80 4) && total == supply)
  let create ← bindCreation r payer proposal system (proposalSeeds cfg.key dp.key) .proposal
  let next ← rewrite {proposal with owner := r.program} .proposal
    [← keyWord cfg.key, ← keyWord dp.key, 0,0,0,count,total]
  return { writes := [next], creation := some create }

private def parseVote (d : ByteArray) : Option (Bool × Nat × Nat) := do
  match (← (d[0]? : Option UInt8)), d.size with
  | 1, 17 => return (true, ← word d 1 8, ← word d 9 8)
  | 2, 9 => return (false, ← word d 1 8, 0)
  | 2, 1 => return (false,0,0)
  | _, _ => none

/-- Subtract the exact previous contribution before adding the live one.
Serialization below rejects both u64 and u128 result overflows. -/
private def adjust (fields : List Nat) (weightAt principalAt oldWeight oldPrincipal amount : Nat) :
    Option (List Nat) := do
  let w ← fields[weightAt]?
  let p ← fields[principalAt]?
  guard (oldWeight ≤ w && oldPrincipal ≤ p)
  return (fields.set weightAt (w-oldWeight + voteWeight amount.toUInt64)).set principalAt
    (p-oldPrincipal + amount)

/-- Op 3. The first back leaves the nonce unchanged. Refresh and retract
consume a live ballot, incrementing the nonce. Action-only retract means
nonce zero on current configs. Old config layouts have a separate exit. -/
def vote (r : Runtime) (now : UInt64) (accounts : List Account) (data : ByteArray) :
    Option Plan := do
  let voter :: cfg :: ballot :: proposal :: position :: pool :: system :: sub :: _ := accounts
    | none
  if [232,240,248].contains cfg.data.size then
    let old ← retractLegacyVote r accounts data
    let call : Call := ⟨old.program,old.accounts,old.data,old.signerSeeds⟩
    return { writes := [{ballot with data := old.ballotAfterSuccess}], cpi := some call }
  let (back,nonce,expected) ← parseVote data
  guard (voter.signer && proposal.owner == r.program && position.writable)
  -- Check the canonical signer binding before projecting the signed CPI.
  let c ← validateConfigIdentity r cfg
  let p ← deserialize .proposal proposal.data
  guard (proposal.data.extract 8 40 == cfg.key)
  if back then guard ((← p[4]?) == 0 && now.toNat < (← c[10]?))
  guard (pool.owner == sub.key && position.owner == sub.key && sub.key == cfg.data.extract 104 136 &&
    pool.key == cfg.data.extract 136 168 &&
    position.key == (r.derive sub.key (subPositionSeeds pool.key voter.key)).1)
  let principal ← readSubPosition position.data pool.key voter.key
  if back then guard (principal > 0 && expected == principal)
  let outstanding ← readSubPoolOutstanding pool.data
  let seeds := ballotSeeds cfg.key voter.key
  guard (ballot.key == (r.derive r.program seeds).1)
  let voterId ← keyWord voter.key
  let (b,create) ← if ballot.data.size == 0 then do
      guard back
      let creation ← bindCreation r voter ballot system seeds .ballot
      pure ([voterId,0,0,0,0], some creation)
    else do
      guard (ballot.owner == r.program && ballot.data.extract 8 40 == voter.key)
      pure (← deserialize .ballot ballot.data, none)
  let target ← keyWord proposal.key
  let prior ← b[1]?
  let live := prior != 0
  guard ((back || live) && (!live || prior == target) && nonce == (← b[4]?))
  let oldWeight := if live then b[2]?.getD 0 else 0
  let oldPrincipal := if live then b[3]?.getD 0 else 0
  let amount := if back then principal else 0
  let newC ← adjust (c.set 8 outstanding) 7 6 oldWeight oldPrincipal amount
  let newP ← adjust p 2 3 oldWeight oldPrincipal amount
  let newTarget := if back then target else 0
  let nextNonce := if live then nonce + 1 else nonce
  let cfgOut ← rewrite cfg .vote newC
  let ballotOut ← rewrite {ballot with owner := r.program} .ballot
    [voterId,newTarget,voteWeight amount.toUInt64,amount,nextNonce]
  let proposalOut ← rewrite proposal .proposal newP
  let lock : Call := ⟨sub.key,[(cfg.key,true,false),(pool.key,false,false),
    (position.key,false,true),(voter.key,true,false)],⟨#[6,if newTarget == 0 then 0 else 1]⟩,
    signerSeeds cfg⟩
  return ⟨[cfgOut,ballotOut,proposalOut],create,some lock⟩

def majority (voted live support : Nat) : Bool :=
  2*voted > live && 2*support > voted

theorem tied_support_rejected (support live : Nat) :
    majority (2*support) live support = false := by simp [majority]

theorem half_turnout_rejected (voted support : Nat) :
    majority voted (2*voted) support = false := by simp [majority]

/-- Op 4. Both strict majorities use principal. Trigger refreshes the
denominator from the pool without overwriting the vote-time snapshot. -/
def trigger (r : Runtime) (now : UInt64) (accounts : List Account)
    (data : ByteArray := ByteArray.empty) : Option Plan := do
  let cranker :: cfg :: proposal :: dist :: dc :: dp :: pool :: _ := accounts | none
  guard (data.size == 0 && cranker.signer && proposal.owner == r.program && dc.writable && dp.writable)
  let c ← validateConfigIdentity r cfg
  let p ← deserialize .proposal proposal.data
  guard (proposal.data.extract 8 40 == cfg.key && (← p[4]?) == 0 &&
    (← c[13]?) == 0 && (← c[14]?) == 0 && now.toNat ≥ (← c[10]?))
  guard (dist.key == cfg.data.extract 40 72 && dc.key == cfg.data.extract 72 104 &&
    dp.key == proposal.data.extract 40 72 && (← word dp.data 84 4) == (← p[5]?) &&
    (← word dp.data 88 8) == (← p[6]?))
  guard (pool.owner == cfg.data.extract 104 136 && pool.key == cfg.data.extract 136 168)
  guard (now.toNat < (← terminalRefundStartSlot pool.data cfg.data))
  let live ← readSubPoolOutstanding pool.data
  guard (majority (← c[6]?) live (← p[3]?))
  let nextC ← rewrite cfg .vote (c.set 13 1)
  let nextP ← rewrite proposal .proposal (p.set 4 1)
  let sealCall : Call := ⟨dist.key,[(cfg.key,true,false),(dc.key,false,true),(dp.key,false,true)],
    ⟨#[3]⟩,signerSeeds cfg⟩
  return { writes := [nextC,nextP], cpi := some sealCall }

/-- Original genesis-vote dispatch. Op 2 ignores its body. Successful
attestations produce empty plans. For op 7 only a live ballot rewrites
the proposal and ballot. Otherwise the config alone is serialized. -/
def processInstruction (r : Runtime) (now : UInt64) (accounts : List Account)
    (instruction : ByteArray) : Option Plan := do
  let tag : UInt8 ← instruction[0]?
  let body := instruction.extract 1 instruction.size
  match tag with
  | 0 => initConfig r now accounts body
  | 2 => registerProposal r accounts
  | 3 => vote r now accounts body
  | 4 => trigger r now accounts body
  | 5 =>
    assertExecuted r accounts body
    return {writes := []}
  | 6 =>
    assertBootstrapEnded r now accounts body
    return {writes := []}
  | 7 =>
    let after ← retireTerminalBallot r now accounts body
    let [_,cfg,_,ballot,proposal] := accounts | none
    let next := {cfg with data := after.config}
    if (hasLiveBallot ballot.data).getD false then
      return {writes := [{proposal with data := after.proposal},
                         {ballot with data := after.ballot},next]}
    return {writes := [next]}
  | _ => none

end DecisionGov.LegacyBallot
