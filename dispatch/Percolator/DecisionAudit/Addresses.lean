import Percolator.DecisionAudit.Receipt

set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM

/-- The shared address check compares the original key to the canonical
    result for the actual seed bytes and leaves its bump at offset 112. -/
def CanonicalCheck : Prop := ∀ (w count program key : Ptr) (s t : SvmState),
  0 < w.toNat → w.toNat % 8 = 0 → count ≤ 5 →
  AboveReceiptBuffer w program → AboveReceiptBuffer w key →
  Adapter.requirePda w count program key s = .ok () t →
  ∃ seeds bump, decodeSignerSeedGroup s.mem w count.toNat = some seeds ∧
    tryFindPda seeds (s.readBytes program 32) = some (s.readBytes key 32, bump) ∧
    t.readU8 (w+112) = bump

end DecisionGov.Promises
