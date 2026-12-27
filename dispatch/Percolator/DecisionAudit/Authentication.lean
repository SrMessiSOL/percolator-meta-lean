import Percolator.DecisionAudit.Receipt
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.DslQuiet

set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- Authentication reserves 136 and 184 bytes of scratch. It preserves all
    memory outside those bytes, the clock slot and the runtime's CPI records. -/
def AuthenticationFrame : Prop := ∀ op, ∀ d : Attempt dispatch op 0, ∀ t,
  authenticate ACC_MEM_LO d.start = .ok () t →
  t.stackSp = STACK_MEM_HI - 320 ∧
  memEqOutside t.mem d.start.mem (inSpan (STACK_MEM_HI - 320) 320) ∧
  t.slot = d.c.slot ∧ t.cpiTrace = [] ∧ DslPdaExt.SameRecord d.start t

/-- The canonical key uses the market's DAO. A veto uses the prior receipt's
    number. A publication uses the ballot number. Bytes come from the input. -/
def AuthenticationAddress : Prop := ∀ op, ∀ d : Attempt dispatch op 0, ∀ t,
  authenticate ACC_MEM_LO d.start = .ok () t →
  let specs := txAccSpecs d.c d.metas d.sg
  let market := accPtr ACC_MEM_LO specs 2
  let receipt := accPtr ACC_MEM_LO specs 5
  let program := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat d.ix.size
  let dao := d.start.readBytes (AccountView.dataPtr market + 117) 32
  let number := if op == VETO then d.start.readU64 (receipt + (ABI.accDataOffset + 40))
    else (d.start.readU32 (market + (ABI.accDataOffset + 8))).toUInt64
  6 ≤ d.metas.length ∧
  d.start.readU64 (market + ABI.accDataLenOffset) = 354 ∧
  102 ≤ d.start.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) ∧
  391 ≤ d.start.readU64 (accPtr ACC_MEM_LO specs 4 + ABI.accDataLenOffset) ∧
  d.start.readU64 (receipt + ABI.accDataLenOffset) = 144 ∧
  (number ≠ 0 ∧ number ≤ 0xffffffff) ∧
  ∃ bump, tryFindPda ([103, 118, 114, 112] ++ dao ++ u64ToLeBytes number)
    (d.start.readBytes program 32) = some (d.start.readBytes (AccountView.keyPtr receipt) 32, bump)

end DecisionGov.Promises
