import DecisionGov.Distribution.Impl.Payout

/-! Payout eligibility and SPL requests. PDA selection and actual
    token movement are separate runtime checks. -/
set_option autoImplicit false
namespace DecisionGov.Distribution.Audit.Payout
open LeanSVM LeanSVM.Verify

/-- A very long window saturates instead of wrapping around. -/
def deadline (sealSlot window : UInt64) : Nat :=
  min (sealSlot.toNat + window.toNat) (2^64 - 1)

/-- Before expiry one can claim any remaining entry in the winner. -/
def ClaimAllowed (sealSlot window slot : UInt64) (index count : UInt32) (amount : UInt64) : Prop :=
  slot.toNat < deadline sealSlot window ∧ index < count ∧ amount ≠ 0

/-- The transfer request pays the entire entry. Only its amount word
    is cleared. Two entries for one recipient remain independent. -/
def ClaimEffect (index : UInt32) (amount paid : UInt64) (offset : Nat) (stored : UInt64) : Prop :=
  paid = amount ∧ offset = 104 + 40 * index.toNat + 32 ∧ stored = 0

/-- Consuming one entry preserves every recipient and each other amount. -/
def ClaimConsumption (i : UInt32) (before after : ByteArray) : Prop :=
  after.size = before.size ∧ byteArrayReadU64 after (104 + 40 * i.toNat + 32) = 0 ∧
  ∀ j : UInt32, 104 + 40 * j.toNat + 40 ≤ before.size →
    let off := 104 + 40 * j.toNat
    byteArrayReadPubkey after off = byteArrayReadPubkey before off ∧
    (j ≠ i → byteArrayReadU64 after (off + 32) = byteArrayReadU64 before (off + 32))

/-- At expiry, including the very first closed slot, any signer can
    request burning the whole live balance. A zero balance needs no CPI. -/
def BurnAllowed (sealSlot window slot : UInt64) : Prop :=
  deadline sealSlot window ≤ slot.toNat

open ClaimRoles in
/-- Only the signer named by the winning entry can claim it. Any
    initialized SPL destination with their key and mint suffices. -/
def ClaimAuthorized (x : Query.Inputs (Fin count)) (i : UInt32) (slot paid : UInt64) : Prop :=
  let c := (x.acct cfg).data
  let p := (x.acct proposal).data
  let t := (x.acct dest).data
  let off := 104 + 40 * i.toNat
  x.signer recipient ∧ byteArrayReadPubkey c 120 ≠ Pubkey.zero ∧
  byteArrayReadPubkey c 120 = x.key proposal ∧ x.key vault = byteArrayReadPubkey c 40 ∧
  byteArrayReadPubkey p off = x.key recipient ∧ byteArrayReadPubkey t 32 = x.key recipient ∧
  (x.acct dest).owner = splTokenProgId ∧ byteArrayRead t 108 = 1 ∧
  byteArrayReadPubkey t 0 = byteArrayReadPubkey c 8 ∧ paid = byteArrayReadU64 p (off + 32) ∧
  ClaimAllowed (byteArrayReadU64 c 152) (byteArrayReadU64 c 104) slot i (byteArrayReadU32 p 84) paid

open BurnRoles in
/-- Any signer may burn the remaining balance of the configured vault
    after the deadline. Neither the supply nor a caller chooses the amount. -/
def BurnAuthorized (x : Query.Inputs (Fin count)) (slot burnt : UInt64) : Prop :=
  let c := (x.acct cfg).data
  let v := (x.acct vault).data
  x.signer cranker ∧ byteArrayReadPubkey c 120 ≠ Pubkey.zero ∧
  x.key vault = byteArrayReadPubkey c 40 ∧ (x.acct vault).owner = splTokenProgId ∧
  byteArrayReadPubkey v 0 = byteArrayReadPubkey c 8 ∧ byteArrayReadPubkey c 8 = x.key mint ∧
  burnt = byteArrayReadU64 v 64 ∧ BurnAllowed (byteArrayReadU64 c 152) (byteArrayReadU64 c 104) slot

end DecisionGov.Distribution.Audit.Payout
