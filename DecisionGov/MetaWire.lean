import Init

/-! Legacy Rust account bytes at percolator-meta d1a147c. Separate from the
    compact GenesisEscrow layout. All integers and 32-byte keys use the exact
    little-endian bytes of the source. Numeric keys here are opaque byte strings.
    A caller must still authenticate account owners and derived addresses. -/
namespace DecisionGov.MetaWire
set_option autoImplicit false

def le (n width : Nat) : ByteArray := Id.run do
  let mut d := ByteArray.empty
  for i in [0:width] do d := d.push (n >>> (8*i)).toUInt8
  return d

def word (d : ByteArray) (off width : Nat) : Option Nat := do
  guard (off + width ≤ d.size)
  let mut n := 0
  for i in [0:width] do n := n + (← d[off+i]?).toNat * 256^i
  return n

def takeU64 (d : ByteArray) : Option (Nat × ByteArray) := do
  return (← word d 0 8, d.extract 8 d.size)

def takeU32 (d : ByteArray) : Option (Nat × ByteArray) := do
  return (← word d 0 4, d.extract 4 d.size)

inductive Layout where
  | distribution | header | vote | ballot | proposal
  deriving BEq, Repr

def tag : Layout → String
  | .distribution => "DISTCFG1"
  | .header => "DISTPRP1"
  | .vote => "GVCONFG1"
  | .ballot => "GVBALOT1"
  | .proposal => "GVPROPV1"

def size : Layout → Nat
  | .distribution => 168
  | .header => 104
  | .vote => 264
  | .ballot => 120
  | .proposal => 112

/-- Serialized field order, including reserved pubkey in the Genesis config.
    The header excludes the packed variable-length distribution entries. -/
def widths : Layout → List Nat
  | .distribution => [32,32,32,8,8,32,8,1]
  | .header => [32,8,32,4,4,8,1]
  | .vote => [32,32,32,32,32,32,8,16,8,1,8,8,8,1,1]
  | .ballot => [32,32,16,8,8]
  | .proposal => [32,32,16,8,1,4,8]

def flags (k : Layout) (fields : List Nat) : Bool :=
  match k with
  | .header => fields[6]?.getD 2 ≤ 1
  | .proposal => fields[4]?.getD 2 ≤ 1
  | .vote => fields[13]?.getD 2 + fields[14]?.getD 2 ≤ 1
  | _ => true

def serialize (k : Layout) (fields : List Nat) : Option ByteArray := do
  guard (fields.length = (widths k).length && flags k fields)
  let mut out := (tag k).toUTF8
  for (w,n) in (widths k).zip fields do
    guard (n < 256^w)
    out := out ++ le n w
  guard (out.size ≤ size k)
  return out ++ le 0 (size k - out.size)

def deserialize (k : Layout) (d : ByteArray) : Option (List Nat) := do
  guard (d.size ≥ size k && d.extract 0 8 == (tag k).toUTF8)
  let mut off := 8
  let mut values := #[]
  for w in widths k do
    values := values.push (← word d off w)
    off := off + w
  guard (flags k values.toList)
  return values.toList

def isSealed (d : ByteArray) : Option Bool := do
  return (← (← deserialize .distribution d)[5]?) != 0

def hasLiveBallot (d : ByteArray) : Option Bool := do
  return (← (← deserialize .ballot d)[1]?) != 0

def entryOffset (index : UInt32) : Nat := 104 + index.toNat * 40
def voteWeight (principal : UInt64) : Nat := principal.toNat

def distributionSeeds (mint authority : ByteArray) (window : UInt64) : List ByteArray :=
  ["dist_config".toUTF8, mint, authority, le window.toNat 8]

def distributionProposalSeeds (cfg : ByteArray) (id : UInt64) : List ByteArray :=
  ["dist_proposal".toUTF8, cfg, le id.toNat 8]

def governanceSeeds (mint pool : ByteArray) (delay start : UInt64) : List ByteArray :=
  ["gv_config".toUTF8, mint, pool, le delay.toNat 8, le start.toNat 8]

def ballotSeeds (cfg owner : ByteArray) := ["gv_ballot".toUTF8, cfg, owner]
def subPositionSeeds (pool owner : ByteArray) := ["subledger_position".toUTF8, pool, owner]
def proposalSeeds (cfg dist : ByteArray) := ["gv_proposal".toUTF8, cfg, dist]

def readBootstrapSchedule (d : ByteArray) : Option (Nat × Nat) := do
  if d.size == 0 then return (38880000, 0)
  guard (d.size = 16)
  let delay ← word d 0 8
  let start ← word d 8 8
  guard (delay > 0 && start + delay < 2^64)
  return (delay, start)

def readSubPosition (d pool owner : ByteArray) : Option Nat := do
  guard (d.size ≥ 97 && d.extract 0 8 == "SUBPOS01".toUTF8)
  guard (d.extract 8 40 == pool && d.extract 40 72 == owner)
  word d 72 8

def readSubPoolOutstanding (d : ByteArray) : Option Nat := do
  guard (d.size ≥ 88 && d.extract 0 8 == "SUBPOOL1".toUTF8)
  word d 80 8

def terminalRefundStartSlot (d cfg : ByteArray) : Option Nat := do
  let values ← deserialize .vote cfg
  guard (d.size ≥ 272 && d.extract 0 8 == "SUBPOOL1".toUTF8)
  let deadline ← word d 240 8
  let window ← word d 248 8
  let start ← word d 256 8
  let delay ← word d 264 8
  guard (window > 0 && window ≤ delay && start + window == deadline)
  guard (start == (← values[12]?) && delay == (← values[11]?) && start + delay == (← values[10]?))
  guard (start + delay + window < 2^64)
  return start + delay + window

/-- Runs after SPL unpack. Frozen accounts can be read but cannot receive claims. -/
def tokenBalance (splOwned : Bool) (state : UInt8) (mint expected : ByteArray)
    (balance : UInt64) : Option UInt64 := do
  guard (splOwned && (state == 1 || state == 2) && mint == expected)
  return balance

def validateRecipientTokenDestination (splOwned : Bool) (state : UInt8)
    (mint owner expectedMint recipient : ByteArray) : Bool :=
  splOwned && state == 1 && mint == expectedMint && owner == recipient

theorem packed (i : UInt32) : entryOffset i + 40 = 104 + (i.toNat + 1) * 40 := by
  unfold entryOffset
  omega

end DecisionGov.MetaWire
