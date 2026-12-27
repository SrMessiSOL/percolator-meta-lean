import DecisionGov.MetaWire

/-!
Pure account checks and projected writes from genesis-vote/src/lib.rs at
percolator-meta d1a147c. These are the original layouts, separate from
GenesisEscrow. The caller supplies runtime account facts, the current slot
and canonical PDA derivation. A projection grants no signing privileges.
The Subledger consumer still checks the market and performs any fund return.
-/
set_option autoImplicit false
namespace DecisionGov.LegacyVote
open MetaWire

structure Account where
  key : ByteArray
  owner : ByteArray
  data : ByteArray := ByteArray.empty
  signer : Bool := false
  writable : Bool := false
  deriving BEq

structure Runtime where
  program : ByteArray
  derive : ByteArray → List ByteArray → ByteArray × UInt8

private def zero := le 0 32
private def address (r : Runtime) (seeds : List ByteArray) := (r.derive r.program seeds).1

/-- Current configuration, including the schedule-bound PDA and stored bump. -/
def validateConfigIdentity (r : Runtime) (cfg : Account) : Option (List Nat) := do
  guard (cfg.owner == r.program)
  let c ← deserialize .vote cfg.data
  let seeds := governanceSeeds (cfg.data.extract 8 40) (cfg.data.extract 136 168)
    (UInt64.ofNat (← c[11]?)) (UInt64.ofNat (← c[12]?))
  let (expected, bump) := r.derive r.program seeds
  guard (cfg.key == expected && bump.toNat == (← c[9]?))
  return c

private def boundProposal (r : Runtime) (cfg proposal : Account) : Option (List Nat) := do
  guard (proposal.owner == r.program)
  let p ← deserialize .proposal proposal.data
  guard (proposal.data.extract 8 40 == cfg.key)
  guard (proposal.key == address r (proposalSeeds cfg.key (proposal.data.extract 40 72)))
  return p

private def boundPool (cfg pool : Account) : Bool :=
  pool.key == cfg.data.extract 136 168 && pool.owner == cfg.data.extract 104 136

/-- Op 5 attests the specific proposal byte. A global execution bit cannot
substitute for it. This also covers proposals sealed before the global bit. -/
def assertExecuted (r : Runtime) (accounts : List Account)
    (data : ByteArray := ByteArray.empty) : Option Unit := do
  let [cfg, proposal] := accounts | none
  guard (data.size == 0)
  let _ ← validateConfigIdentity r cfg
  let p ← boundProposal r cfg proposal
  guard ((← p[4]?) == 1)

/-- Op 6 attests the end slot and pool binding only. -/
def assertBootstrapEnded (r : Runtime) (now : UInt64) (accounts : List Account)
    (data : ByteArray := ByteArray.empty) : Option Unit := do
  let [cfg, pool] := accounts | none
  guard (data.size == 0)
  let c ← validateConfigIdentity r cfg
  guard (boundPool cfg pool && now.toNat ≥ (← c[10]?))

structure Retirement where
  config : ByteArray
  ballot : ByteArray
  proposal : ByteArray
  deriving BEq

-- Rust rewrites the record and its padding, preserving any trailing allocation.
private def rewrite (layout : Layout) (old : ByteArray) (fields : List Nat) : Option ByteArray := do
  return (← serialize layout fields) ++ old.extract (size layout) old.size

/-- Transition of the two mutually exclusive bytes at offsets 257 and 258.
Proof of a legacy winner supersedes an earlier fallback observation. -/
def terminalFlags (executed evidence : Bool) (now refundStart : Nat) : Option (Nat × Nat) :=
  if executed || evidence then some (1,0)
  else if now ≥ refundStart then some (0,1) else none

theorem no_early_fallback {now start : Nat} (early : now < start) :
    terminalFlags false false now start = none := by
  simp [terminalFlags, Nat.not_le.mpr early]

theorem legacy_winner_restores_execution (executed : Bool) (now start : Nat) :
    terminalFlags executed true now start = some (1,0) := by simp [terminalFlags]

/-- Op 7. The configured subledger pool signs. A missing or already clear
ballot only updates the config flags. The ballot nonce and outstanding
principal remain unchanged when both vote tallies are reduced. -/
def retireTerminalBallot (r : Runtime) (now : UInt64) (accounts : List Account)
    (data : ByteArray := ByteArray.empty) : Option Retirement := do
  let [pool,cfg,owner,ballot,proposal] := accounts | none
  guard (data.size == 0 && pool.signer && cfg.writable && boundPool cfg pool)
  let c ← validateConfigIdentity r cfg
  guard (now.toNat ≥ (← c[10]?))
  let start ← terminalRefundStartSlot pool.data cfg.data
  guard (ballot.key == address r (ballotSeeds cfg.key owner.key))
  let live ← if ballot.data.size == 0 then do
      guard (ballot.owner == zero)
      pure false
    else do
      guard (ballot.owner == r.program && ballot.data.extract 8 40 == owner.key)
      hasLiveBallot ballot.data
  let executed := (← c[13]?) == 1
  if !live then
    let (e,f) ← terminalFlags executed false now.toNat start
    let cfgData ← rewrite .vote cfg.data ((c.set 13 e).set 14 f)
    return ⟨cfgData, ballot.data, proposal.data⟩
  guard (ballot.writable && proposal.writable && proposal.key == ballot.data.extract 40 72)
  let p ← boundProposal r cfg proposal
  let b ← deserialize .ballot ballot.data
  let (e,f) ← terminalFlags executed ((← p[4]?) == 1) now.toNat start
  let weight ← b[2]?
  let principal ← b[3]?
  let support ← p[2]?
  let backed ← p[3]?
  let cast ← c[7]?
  let voted ← c[6]?
  guard (weight ≤ support && weight ≤ cast && principal ≤ backed && principal ≤ voted)
  let p' := (p.set 2 (support-weight)).set 3 (backed-principal)
  let c' := (((c.set 6 (voted-principal)).set 7 (cast-weight)).set 13 e).set 14 f
  let b' := ((b.set 1 0).set 2 0).set 3 0
  return ⟨← rewrite .vote cfg.data c', ← rewrite .ballot ballot.data b',
          ← rewrite .proposal proposal.data p'⟩

structure UnlockPlan where
  program : ByteArray
  /-- CPI accounts as (key, signer, writable). -/
  accounts : List (ByteArray × Bool × Bool)
  data : ByteArray
  signerSeeds : List ByteArray
  ballotAfterSuccess : ByteArray

/-- Op 3 legacy branch only, with raw action data after the outer opcode.
Old configs and proposals are untouched. Apply the ballot clear only if the
Subledger unlock CPI succeeds. The two writable checks model runtime writes. -/
def retractLegacyVote (r : Runtime) (accounts : List Account) (data : ByteArray) :
    Option UnlockPlan := do
  let voter :: cfg :: ballot :: proposal :: position :: pool :: _system :: sub :: _ := accounts
    | none
  guard (data.data == #[2] && voter.signer && cfg.owner == r.program && proposal.owner == r.program)
  let (bumpOff, ballotLen, stop) ← match cfg.data.size with
    | 232 => some (224,112,88)
    | 240 | 248 => some (232,120,96)
    | _ => none
  guard (cfg.data.extract 0 8 == "GVCONFG1".toUTF8)
  let coin := cfg.data.extract 8 40
  let program := cfg.data.extract 104 136
  let configured := cfg.data.extract 136 168
  let bump ← cfg.data[bumpOff]?
  let byCoin := ["gv_config".toUTF8, coin]
  let byPool := byCoin ++ [configured]
  let matchesPda := fun seeds => r.derive r.program seeds == (cfg.key,bump)
  let poolMatch := matchesPda byPool
  let coinMatch := cfg.data.size == 232 && matchesPda byCoin
  guard (coinMatch != poolMatch)
  guard (ballot.owner == r.program && ballot.writable && position.owner == program &&
    position.writable && pool.owner == program && pool.key == configured && sub.key == program)
  guard (position.key == (r.derive program (subPositionSeeds pool.key voter.key)).1)
  let _ ← readSubPosition position.data pool.key voter.key
  guard (ballot.key == address r (ballotSeeds cfg.key voter.key))
  guard (ballot.data.size == ballotLen && ballot.data.extract 0 8 == "GVBALOT1".toUTF8 &&
    ballot.data.extract 8 40 == voter.key && ballot.data.extract 40 72 == proposal.key &&
    proposal.key != zero)
  let cleared := ballot.data.extract 0 40 ++ le 0 (stop-40) ++ ballot.data.extract stop ballotLen
  let seeds := (if coinMatch then byCoin else byPool) ++ [ByteArray.mk #[bump]]
  return ⟨program, [(cfg.key,true,false), (pool.key,false,false), (position.key,false,true),
    (voter.key,true,false)], ⟨#[6,0]⟩, seeds, cleared⟩

end DecisionGov.LegacyVote
