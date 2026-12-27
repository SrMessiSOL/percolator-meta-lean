import Percolator.GovernanceModule

/-! The address shared by reservation, publication and veto. -/
set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- The caller puts the 136-byte scratch buffer below the serialized input. -/
def AboveReceiptBuffer (w p : Ptr) : Prop :=
  w.toNat + 136 ≤ p.toNat ∧ p.toNat + 32 ≤ 2 ^ 64

/-- Success must bind the original key to the runtime's canonical address for
    "gvrp", the original DAO and the zero-extended proposal number. -/
def ReceiptBound : Prop := ∀ (w program realm number expected : Ptr) (s t : SvmState),
  0 < w.toNat → w.toNat % 8 = 0 → AboveReceiptBuffer w program →
  AboveReceiptBuffer w realm → AboveReceiptBuffer w expected →
  receiptSeeds w program realm number expected s = .ok () t →
  (number ≠ 0 ∧ number ≤ 0xffffffff) ∧
  ∃ bump, tryFindPda ([103, 118, 114, 112] ++ s.readBytes realm 32 ++ u64ToLeBytes number)
    (s.readBytes program 32) = some (s.readBytes expected 32, bump)

end DecisionGov.Promises
