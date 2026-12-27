import Init

/-!
Canonical proposal account bytes for aeyakovenko/percolator-lean at
8504f03c9fceba94c1f2bf6dcb0d2b74b3236329.

* Governance/Impl/Layout.lean declares GovProposal and its discriminants.
* Governance/Impl/Propose.lean writes the first word with byte 7 clear.
* Incentives/Impl/Veto.lean declares the 144-byte proposalSpec.

This codec handles account data only. Decoding does not authenticate an
account or authorize a change. A consumer must check owner, lamports, realm,
proposal status, action, target and its own application rules separately.
-/

set_option autoImplicit false

namespace DecisionGov.Wire

def size : Nat := 144
def zeroKey : ByteArray := ⟨Array.replicate 32 0⟩

/-- The magic and the unused high byte of the first word are implicit. -/
structure GovProposal where
  passed : UInt8             -- 4: open = 0, passed = 1, vetoed = 2
  actionKind : UInt8         -- 5: add target = 0, set weight = 1, set rate = 2, veto = 3
  targetKind : UInt8         -- 6: opaque to ApplyWeight
  realm : ByteArray          -- 8
  proposalId : UInt64        -- 40
  targetKey : ByteArray      -- 48
  receiptProgram : ByteArray -- 80
  newValue : UInt64          -- 112
  votingEndSlot : UInt64     -- 120
  snapshotSupply : UInt64    -- 128
  yesVotes : UInt64          -- 136
  deriving BEq, Inhabited

private def put64 (buf : ByteArray) (x : UInt64) : ByteArray := Id.run do
  let mut out := buf
  for i in [0:8] do
    out := out.push ((x >>> UInt64.ofNat (8 * i)).toUInt8)
  return out

private def get64 (buf : ByteArray) (offset : Nat) : Option UInt64 := do
  let mut x : UInt64 := 0
  for i in [0:8] do
    let b ← buf[offset + i]?
    x := x ||| (b.toUInt64 <<< UInt64.ofNat (8 * i))
  return x

/-- Emit exactly one GVRP account. Keys are raw 32-byte public keys. -/
def encode (p : GovProposal) : Option ByteArray := do
  guard (p.passed ≤ 2 && p.actionKind ≤ 3)
  guard (p.realm.size == 32 && p.targetKey.size == 32 && p.receiptProgram.size == 32)
  let header : ByteArray := ⟨#[0x47, 0x56, 0x52, 0x50, p.passed, p.actionKind, p.targetKind, 0]⟩
  let keys := put64 (header ++ p.realm) p.proposalId ++ p.targetKey ++ p.receiptProgram
  let values := put64 (put64 keys p.newValue) p.votingEndSlot
  return put64 (put64 values p.snapshotSupply) p.yesVotes

/-- Accept only the canonical producer format. The upstream generic
    proposalSpec checks size and tag, leaving specific fields to each action. -/
def decode (data : ByteArray) : Option GovProposal := do
  guard (data.size == size)
  guard ((data.extract 0 4).data == #[0x47, 0x56, 0x52, 0x50])
  let passed ← data[4]?
  let actionKind ← data[5]?
  let targetKind ← data[6]?
  let padding ← data[7]?
  guard (passed ≤ 2 && actionKind ≤ 3 && padding == 0)
  return {
    passed, actionKind, targetKind
    realm := data.extract 8 40
    proposalId := ← get64 data 40
    targetKey := data.extract 48 80
    receiptProgram := data.extract 80 112
    newValue := ← get64 data 112
    votingEndSlot := ← get64 data 120
    snapshotSupply := ← get64 data 128
    yesVotes := ← get64 data 136
  }

/- A fixture independent of the codec. After the header every byte is its
   absolute position. The last two words exercise the unsigned high bit. -/
private def seqBytes (start count : Nat) : ByteArray :=
  ⟨((List.range count).map (fun i => UInt8.ofNat (start + i))).toArray⟩

private def sample : GovProposal :=
  ⟨1, 1, 2, seqBytes 8 32, 0x2f2e2d2c2b2a2928, seqBytes 48 32, seqBytes 80 32,
   0x7776757473727170, 0x7f7e7d7c7b7a7978, 0x8786858483828180, 0x8f8e8d8c8b8a8988⟩

private def fixture : ByteArray :=
  ByteArray.mk #[0x47, 0x56, 0x52, 0x50, 1, 1, 2, 0] ++ seqBytes 8 136

#guard encode sample == some fixture
#guard decode fixture == some sample
#guard (decode (fixture.extract 0 143)).isNone
#guard (decode (fixture.push 0)).isNone
#guard (decode (fixture.set! 0 0)).isNone
#guard (decode (fixture.set! 4 3)).isNone
#guard (decode (fixture.set! 5 4)).isNone
#guard (decode (fixture.set! 7 1)).isNone
#guard (encode { sample with passed := 3 }).isNone
#guard (encode { sample with actionKind := 4 }).isNone
#guard (encode { sample with realm := seqBytes 0 31 }).isNone
#guard (encode { sample with targetKey := seqBytes 0 33 }).isNone
#guard (encode { sample with receiptProgram := ByteArray.empty }).isNone
#guard (encode { sample with passed := 2, actionKind := 3, newValue := 0xffffffffffffffff }
  |>.bind decode) == some { sample with passed := 2, actionKind := 3, newValue := 0xffffffffffffffff }

end DecisionGov.Wire
