import DecisionGov.Adapter
import DecisionGov.Fixture
import DecisionGov.Schedule

/-! Run the actual adapter entrypoint with the pinned LeanSVM pure interpreter.
    The snapshots emulate a CPI. They never invoke Squads or contact a cluster. -/
set_option autoImplicit false
namespace DecisionGov.Replay
open LeanSVM
namespace F
export DecisionGov.Fixture (vault ephemeral futarchy squads transaction output program dao
    target metaOwner squadsOwner futarchyData squadsData transactionData ixData)
end F

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def le (n : Nat) (width : Nat := 8) : ByteArray :=
  ⟨((List.range width).map (fun i => UInt8.ofNat (n >>> (8*i)))).toArray⟩

def blob (key owner contents : ByteArray) (signer writable : Bool) (balance : Nat := 9000000) :
    ByteArray :=
  let head : ByteArray := ⟨#[255, signer.toUInt8, writable.toUInt8, 0]⟩
  let pad := (8 - contents.size % 8) % 8
  head ++ le contents.size 4 ++ key ++ owner ++ le balance ++ le contents.size ++
    contents ++ zeros (10240 + pad) ++ le 42

structure Request where
  market : ByteArray := F.futarchyData
  squad : ByteArray := F.squadsData
  tx : ByteArray := F.transactionData
  action : ByteArray := F.ixData
  receipt : ByteArray := zeros 144
  destination : ByteArray := F.output
  receiptOwner : ByteArray := F.program
  proposalOwner : ByteArray := F.metaOwner
  sqOwner : ByteArray := F.squadsOwner
  vtOwner : ByteArray := F.squadsOwner
  hasVault : Bool := true
  hasEphemeral : Bool := true
  writable : Bool := true
  balance : Nat := 9000000
  slot : UInt64 := 12000
  count : Nat := 6
  vaultKey : ByteArray := F.vault
  ephemeralKey : ByteArray := F.ephemeral
  dup : Bool := false

def image (r : Request) : ByteArray × Nat :=
  let start := le r.count ++ blob r.vaultKey Wire.zeroKey (zeros 0) r.hasVault true ++
    blob r.ephemeralKey Wire.zeroKey (zeros 0) r.hasEphemeral false ++
    blob F.futarchy r.proposalOwner r.market false false ++
    blob F.squads r.sqOwner r.squad false false ++
    blob F.transaction r.vtOwner r.tx false false
  let output := if r.dup then le 3 else
    blob r.destination r.receiptOwner r.receipt false r.writable r.balance
  (start ++ output ++ le r.action.size ++ r.action ++ F.program, start.size + 88)

def inputBase : UInt64 := 0x400000000

def execute (r : Request) : UInt64 × ByteArray :=
  let (data, off) := image r
  let before : SvmState := {
    slot := r.slot
    mem := fun addr => data[(addr - inputBase).toNat]?.getD 0 }
  let (code, after) := SolanaM.runEntry (Adapter.entrypoint inputBase) before
  let out := (List.range r.receipt.size).map fun i =>
    after.readU8 (inputBase + (off + i).toUInt64)
  (code, ⟨out.toArray⟩)

def flip (bs : ByteArray) (i : Nat) : ByteArray :=
  bs.set! i (bs[i]! ^^^ 1)

def changed (bs : ByteArray) (off : Nat) (x : ByteArray) : ByteArray :=
  bs.extract 0 off ++ x ++ bs.extract (off + x.size) bs.size

def invalid : List (String × Request) :=
  [ ("failed market", { market := F.futarchyData.set! 52 3 })
  , ("pending market", { market := F.futarchyData.set! 52 1 })
  , ("draft market", { market := F.futarchyData.set! 52 0 })
  , ("unapproved Squads", { squad := F.squadsData.set! 48 1 })
  , ("already executed", { squad := F.squadsData.set! 48 5 })
  , ("wrong voter", { squad := flip F.squadsData 62 })
  , ("wrong DAO", { market := flip F.futarchyData 117 })
  , ("wrong proposal", { market := flip F.futarchyData 186 })
  , ("wrong index", { tx := flip F.transactionData 72 })
  , ("zero proposal number", { market := changed F.futarchyData 8 (le 0 4) })
  , ("unknown layout", { market := F.futarchyData.push 0 })
  , ("short proposal", { squad := F.squadsData.extract 0 60 })
  , ("wrong discriminator", { market := flip F.futarchyData 0 })
  , ("wrong transaction kind", { tx := flip F.transactionData 0 })
  , ("wrong Futarchy owner", { proposalOwner := F.squadsOwner })
  , ("wrong Squads owner", { sqOwner := F.metaOwner })
  , ("wrong transaction owner", { vtOwner := F.metaOwner })
  , ("vault did not sign", { hasVault := false })
  , ("ephemeral did not sign", { hasEphemeral := false })
  , ("wrong action", { action := F.ixData.set! 0 2 })
  , ("changed weight", { action := flip F.ixData 33 })
  , ("changed target", { action := flip F.ixData 1 })
  , ("changed expiration", { action := flip F.ixData 41 })
  , ("extra instruction byte", { action := F.ixData.push 0 })
  , ("wrong adapter in message", { tx := flip F.transactionData 191 })
  , ("another call in message", { tx := F.transactionData.set! 319 2 })
  , ("account order", { tx := flip F.transactionData 331 })
  , ("lookup tables", { tx := flip F.transactionData 387 })
  , ("wrong receipt key", { destination := F.dao })
  , ("receipt owned by another program", { receiptOwner := F.metaOwner })
  , ("empty receipt balance", { balance := 0 })
  , ("receipt read only", { writable := false })
  , ("receipt too short", { receipt := zeros 143 })
  , ("unexpected account", { count := 7 })
  , ("duplicate receipt stub", { dup := true })
  , ("expired at boundary", { slot := 20000 })
  , ("over weight cap even when voted", {
       action := changed F.ixData 33 (le 10001)
       tx := changed F.transactionData 371 (le 10001) })
  , ("wrong PDA bump", { market := flip F.futarchyData 149 })
  , ("substitute vault in both places", {
       vaultKey := F.dao
       tx := changed F.transactionData 95 F.dao })
  , ("substitute transaction signer in both places", {
       ephemeralKey := F.target
       tx := changed F.transactionData 127 F.target }) ]

/-- Model the external Incentives replay marker for one proposal account.
    Actual Percolator creates a PDA per (cfg, proposal), reusable only after expiry. -/
def consumeOnce (s : Schedule.State) (slot : Nat) (consumed : Bool) (bytes : ByteArray) :
    Option (Schedule.State × Bool) := do
  guard (!consumed)
  let p ← Wire.decode bytes
  guard (p.votingEndSlot.toNat ≤ slot)
  return (← Schedule.applyWeight s slot p, true)

def test : IO Unit := do
  let (code, bytes) := execute {}
  unless code == 0 do throw (IO.userError s!"valid fixture rejected with {code}")
  let expected : Wire.GovProposal :=
    ⟨1, 1, 0, F.dao, 7, F.target, Wire.zeroKey, 500, 12000, 0, 0⟩
  unless Wire.encode expected == some bytes && Wire.decode bytes == some expected do
    throw (IO.userError "proposal account differs from ABI")
  IO.println "PASS  MetaDAO #7 / Squads tx 42 -> 144-byte GovProposal, 500 bps"
  let s : Schedule.State := ⟨F.dao, F.target, 10000, 100, 2, 300, 0, 0, 6, 7000⟩
  let some (next, used) := consumeOnce s 12000 false bytes
    | throw (IO.userError "expected schedule")
  unless next.pendingActivateEpoch == 22 && next.weightReserve == 7200 &&
      Schedule.inEffect next.activeWeight next.pendingWeight next.pendingActivateEpoch 21 == 300 &&
      Schedule.inEffect next.activeWeight next.pendingWeight next.pendingActivateEpoch 22 == 500 do
    throw (IO.userError "invalid scheduling")
  IO.println "PASS  model of ApplyWeight: 300 bps to 500 bps at epoch 22, reserve 7200 bps"
  unless (consumeOnce next 12001 used bytes).isNone && (consumeOnce next 12400 false bytes).isNone do
    throw (IO.userError "duplicate or expired application")
  let (again, sameBytes) := execute { receipt := bytes }
  unless again != 0 && sameBytes == bytes do throw (IO.userError "republished")
  IO.println "PASS  publication replay, application replay and application expiry rejected"
  for (name, bad) in invalid do
    let (err, after) := execute bad
    unless err != 0 do throw (IO.userError s!"accepted invalid fixture: {name}")
    unless bad.dup || after == bad.receipt do throw (IO.userError s!"receipt modified: {name}")
  IO.println s!"PASS  {invalid.length} invalid cases rejected"
  IO.println "PASS  pure LeanSVM replay complete"

end DecisionGov.Replay
