import DecisionGov.Distribution.Impl.Create

/-! Distribution creation promises, with decoded instruction arguments.
    Allowed covers the Handler gate before System is called. Effect describes
    the bytes written after allocation. PDA derivation, the availability of
    rent funds and System CPI success are separate runtime obligations. -/
set_option autoImplicit false
namespace DecisionGov.Distribution.Audit
open LeanSVM LeanSVM.Verify

section
open InitAccounts

/-- A fixed COIN supply with no mint or freeze authority. The whole supply
    is already under the new config's control in a valid SPL account. -/
def InitAllowed (x : Query.Inputs (Fin count)) (window supply : UInt64) : Prop :=
  let m := (x.acct mint).data
  let v := (x.acct vault).data
  x.signer payer ∧ x.writable cfg ∧ UInt64.ofNat (x.acct cfg).data.size = 0 ∧
  UInt64.ofNat m.size = 82 ∧ UInt64.ofNat v.size = 165 ∧
  x.key sys = Pubkey.zero ∧ (x.acct mint).owner = splTokenProgId ∧
  (x.acct vault).owner = splTokenProgId ∧
  byteArrayRead m 45 = 1 ∧ byteArrayReadU32 m 0 = 0 ∧ byteArrayReadU32 m 46 = 0 ∧
  byteArrayRead v 108 = 1 ∧ byteArrayReadU32 v 72 ≤ 1 ∧
  byteArrayReadU32 v 109 ≤ 1 ∧ byteArrayReadU32 v 129 ≤ 1 ∧
  byteArrayReadPubkey v 0 = x.key mint ∧ byteArrayReadPubkey v 32 = x.key cfg ∧
  window ≠ 0 ∧ supply ≠ 0 ∧ byteArrayReadU64 m 36 = supply ∧ supply ≤ byteArrayReadU64 v 64

/-- The authority is the one chosen at creation. No proposal has won. -/
def InitEffect (x : Query.Inputs (Fin count)) (window supply : UInt64)
    (bump : UInt8) (after : ByteArray) : Prop :=
  after.size = 168 ∧ byteArrayReadU64 after 0 = 0x3147464354534944 ∧
  byteArrayReadPubkey after 8 = x.key mint ∧ byteArrayReadPubkey after 40 = x.key vault ∧
  byteArrayReadPubkey after 72 = x.key authority ∧ byteArrayReadU64 after 104 = window ∧
  byteArrayReadU64 after 112 = supply ∧ byteArrayReadPubkey after 120 = Pubkey.zero ∧
  byteArrayReadU64 after 152 = 0 ∧ byteArrayReadU64 after 160 = bump.toUInt64
end

section
open CreateAccounts

/-- Anyone may sign to propose before sealing. The config's authority
    need not be the creator. The protocol supports at most 10,000 entries. -/
def CreateAllowed (x : Query.Inputs (Fin count)) (capacity : UInt32) : Prop :=
  let c := x.acct cfg
  x.signer creator ∧ c.owner = x.pid ∧ c.lamports ≠ 0 ∧
  168 ≤ UInt64.ofNat c.data.size ∧ byteArrayReadU64 c.data 0 = 0x3147464354534944 ∧
  x.writable proposal ∧ UInt64.ofNat (x.acct proposal).data.size = 0 ∧
  byteArrayReadPubkey c.data 120 = Pubkey.zero ∧ 0 < capacity ∧ capacity ≤ 10000

/-- A fresh header records the creator and capacity. Its entry count,
    total amount, sealed flag and padding are all zero. -/
def CreateEffect (x : Query.Inputs (Fin count)) (id : UInt64)
    (capacity : UInt32) (after : ByteArray) : Prop :=
  after.size = 104 ∧ byteArrayReadU64 after 0 = 0x3150525054534944 ∧
  byteArrayReadPubkey after 8 = x.key cfg ∧ byteArrayReadU64 after 40 = id ∧
  byteArrayReadPubkey after 48 = x.key creator ∧ byteArrayReadU64 after 80 = capacity.toUInt64 ∧
  byteArrayReadU64 after 88 = 0 ∧ byteArrayReadU64 after 96 = 0
end

end DecisionGov.Distribution.Audit
