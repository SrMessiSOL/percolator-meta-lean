import Percolator.GovernanceModule
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.DslCreateRecordChain

set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslCreateRecord Percolator.GovernanceModule

/-- A reservation can only call System. At instruction commit the payer covers just the
    missing rent of a blank 144-byte receipt. When charged, the payer has no data.
    Every other account reads as before.
    The target must be the canonical address of the DAO and proposal number in the instruction. -/
def Reservation : Prop := ∀ op, ∀ d : Attempt dispatch op 3, d.metas.length = 3 → d.ok →
  let payer := (d.metas[0]'(by have := d.enough; omega)).key
  let target := (d.metas[1]'(by have := d.enough; omega)).key
  let system := (d.metas[2]'(by have := d.enough; omega)).key
  let old := d.c.acctOrEmpty target
  let number := byteArrayReadU64 d.ix 33
  let dao := byteArrayReadPubkey d.ix 1
  number ≠ 0 ∧ number ≤ 0xffffffff ∧
  (∃ bump, tryFindPda ([103, 118, 114, 112] ++ pubkeyToBytes dao ++ u64ToLeBytes number)
    (pubkeyToBytes d.pid) = some (pubkeyToBytes target, bump)) ∧
  payer ∈ d.sg ∧ payer ≠ target ∧ system = systemProgId ∧
  old.owner = systemProgId ∧ old.data.size = 0 ∧
  (∀ call ∈ d.calls, call.program = pubkeyToBytes systemProgId) ∧
  ∃ rent : UInt64, rent.toNat = rentExemptMinBalance d.c.rent 144 ∧ 0 < rent.toNat ∧
    topUp old.lamports rent ≤ (d.c.acctOrEmpty payer).lamports ∧
    old.lamports.toNat + (topUp old.lamports rent).toNat < 2 ^ 64 ∧
    (topUp old.lamports rent ≠ 0 → (d.c.acctOrEmpty payer).data.size = 0) ∧
    d.committed.acctOrEmpty = createRecordEffect d.c d.pid payer target rent 144 []

end DecisionGov.Promises
