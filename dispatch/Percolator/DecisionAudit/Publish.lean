import Percolator.GovernanceModule

/-! Conditions on the six-account Handler input, after PDA authentication.
    Names, values and expiries in the call must match the one instruction
    actually stored in Squads. The voted expiry is the first excluded slot. -/
set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.GovernanceModule.Decision

abbrev Call := Query.Inputs (Fin count)

/-- The decision, read independently of the Handler. -/
def decoded (x : Call) : DecisionData :=
  let m := (x.acct market).data
  ⟨byteArrayRead x.ix 0, byteArrayRead m 52, byteArrayRead (x.acct approval).data 48,
    byteArrayReadU32 m 8, byteArrayReadU64 (x.acct receipt).data 0, byteArrayReadPubkey m 117,
    byteArrayReadPubkey x.ix 1, byteArrayReadU64 x.ix 33, byteArrayReadU64 x.ix 41⟩

/-- The two signers, program-owned receipt and versioned account formats. -/
def Accounts (x : Call) (size : UInt64) : Prop :=
  let m := (x.acct market).data
  let a := (x.acct approval).data
  let t := (x.acct txn).data
  let r := x.acct receipt
  x.signer vault ∧ x.signer ephemeral ∧
  UInt64.ofNat m.size = 354 ∧ byteArrayReadU64 m 0 = 0x21358874bbbd5e1a ∧
  102 ≤ UInt64.ofNat a.size ∧ byteArrayReadU64 a 0 = 0x21358874bbbd5e1a ∧
  UInt64.ofNat t.size = size ∧ byteArrayReadU64 t 0 = 0xcfa20e5164a2faa8 ∧
  x.writable receipt ∧ r.owner = x.pid ∧ r.lamports ≠ 0 ∧ UInt64.ofNat r.data.size = 144

/-- The MetaDAO proposal names this Squads approval. Its sole approving
    member is the DAO. The vault transaction has the same multisig and index. -/
def Approval (x : Call) : Prop :=
  let m := (x.acct market).data
  let a := (x.acct approval).data
  let t := (x.acct txn).data
  (x.acct market).owner = ⟨0x9cc85aef75e10bd7, 0x98e5ae04e6ee0c4f, 0x912bca4adf225b12, 0x78661236e367c505⟩ ∧
  (x.acct approval).owner = ⟨0x6823e247cec48106, 0x09af87c85e55b1b8, 0xf5a36cb6fb7efc2e, 0xa8b79cacd468bf2f⟩ ∧
  (x.acct txn).owner = (x.acct approval).owner ∧
  byteArrayReadU32 a 58 = 1 ∧ byteArrayReadPubkey a 62 = byteArrayReadPubkey m 117 ∧
  byteArrayReadU32 a 94 = 0 ∧ byteArrayReadU32 a 98 = 0 ∧
  byteArrayReadPubkey m 186 = x.key approval ∧ byteArrayReadPubkey a 8 = byteArrayReadPubkey t 8 ∧
  byteArrayReadU64 a 40 = byteArrayReadU64 t 72

/-- One stored instruction for this program, the six accounts in order,
    and the exact shared payload. Each variant checks its own tail below. -/
def Message (x : Call) (l : Nat) : Prop :=
  let t := (x.acct txn).data
  let d := decoded x
  byteArrayRead t 81 = 0 ∧ byteArrayReadU32 t 83 = 1 ∧
  byteArrayRead t 88 = 2 ∧ byteArrayRead t 89 = 1 ∧ byteArrayRead t 90 = 1 ∧
  byteArrayReadU32 t 91 = 7 ∧ byteArrayReadPubkey t 95 = x.key vault ∧
  byteArrayReadPubkey t 127 = x.key ephemeral ∧ byteArrayReadPubkey t 159 = x.key receipt ∧
  byteArrayReadPubkey t 191 = x.pid ∧ byteArrayReadPubkey t 223 = x.key market ∧
  byteArrayReadPubkey t 255 = x.key approval ∧ byteArrayReadPubkey t 287 = x.key txn ∧
  byteArrayReadU32 t 319 = 1 ∧ byteArrayRead t 323 = 3 ∧ byteArrayReadU32 t 324 = 6 ∧
  byteArrayReadU32 t 328 = 0x05040100 ∧ byteArrayRead t 332 = 6 ∧ byteArrayRead t 333 = 2 ∧
  byteArrayReadU32 t 334 = UInt32.ofNat l ∧ byteArrayRead t 338 = d.op ∧
  byteArrayReadPubkey t 339 = d.target ∧ byteArrayReadU64 t 371 = d.value ∧
  byteArrayReadU64 t 379 = d.expiry

def Envelope (x : Call) (size : UInt64) (l : Nat) : Prop :=
  Accounts x size ∧ UInt64.ofNat x.ix.size = UInt64.ofNat l ∧ Approval x ∧ Message x l

/-- Passed by MetaDAO, approved by Squads, unused receipt, valid value and time. -/
def MayPublish (d : DecisionData) (slot : UInt64) : Prop :=
  d.result = 2 ∧ d.status = 3 ∧ d.number ≠ 0 ∧ d.previous = 0 ∧ d.value ≤ 10000 ∧ slot < d.expiry

def expectedTarget (x : Call) : NewTarget :=
  ⟨decoded x, byteArrayRead x.ix 49, byteArrayReadPubkey x.ix 50⟩

def AddTargetAllowed (x : Call) (slot : UInt64) : Prop :=
  let t := (x.acct txn).data
  let d := decoded x
  Envelope x 424 82 ∧ d.op = ADD_TARGET ∧ byteArrayRead x.ix 49 ≤ 2 ∧
  byteArrayRead t 387 = byteArrayRead x.ix 49 ∧ byteArrayReadPubkey t 388 = byteArrayReadPubkey x.ix 50 ∧
  byteArrayReadU32 t 420 = 0 ∧ MayPublish d slot

def ParameterAllowed (x : Call) (slot : UInt64) : Prop :=
  let d := decoded x
  Envelope x 391 49 ∧ byteArrayReadU32 (x.acct txn).data 387 = 0 ∧
  (d.op = SET_WEIGHT ∨ (d.op = SET_RATE ∧ d.target = Pubkey.zero)) ∧ MayPublish d slot

end DecisionGov.Promises
