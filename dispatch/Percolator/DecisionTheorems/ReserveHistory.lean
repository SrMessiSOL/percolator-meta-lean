import Percolator.DecisionTheorems.Reservation
import Percolator.DecisionTheorems.Receipt
import Percolator.DecisionBridge

/-! A reservation and transaction cleanup both preserve the view read by Incentives. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace DecisionGov.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslCreateRecord
open Percolator.GovernanceModule Percolator.Incentives DecisionGov.Promises

/-- A live proposal always has lamports. Cleanup removes only accounts without them. -/
theorem project_removeEmptied (gov : Pubkey) (old new : Chain) :
    project gov (removeEmptied old new) = project gov new := by
  funext k
  cases get : new.accts k with
  | none => simp only [project, IsGovProposal, IsRecord, govProposalAt, Chain.acctOrEmpty, removeEmptied, get]
  | some a =>
    by_cases drop : a.lamports = 0 ∧ ¬ SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)
    · have gone : (removeEmptied old new).accts k = none := by simp [removeEmptied, get, drop]
      simp [project, IsGovProposal, IsRecord, Chain.acctOrEmpty, gone, get, drop.1]
    · have kept : (removeEmptied old new).accts k = some a := by simp [removeEmptied, get, drop]
      simp only [project, IsGovProposal, IsRecord, govProposalAt, Chain.acctOrEmpty, kept, get]

theorem project_after_committed {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat}
    (d : Attempt entry op n) : project d.pid d.after = project d.pid d.committed := by
  unfold Attempt.after
  cases h : d.result with
  | none => simp only [Attempt.committed, h]
  | some _ => exact project_removeEmptied _ _ _

/-- The target has no data before reservation and a zero tag afterwards.
    The payer either pays nothing or has no data, so neither is a proposal
    whose status or lifetime can be changed by the rent transfer. -/
private theorem blank_record {c final : Chain} {gov payer target : Pubkey} {rent : UInt64}
    (fresh : (c.acctOrEmpty target).data.size = 0)
    (charged : topUp (c.acctOrEmpty target).lamports rent ≠ 0 → (c.acctOrEmpty payer).data.size = 0)
    (effect : final.acctOrEmpty = createRecordEffect c gov payer target rent 144 []) :
    project gov final = project gov c := by
  funext k
  by_cases dest : k = target
  · subst k
    have initial : ¬ IsGovProposal c gov target := fun h =>
      absurd (fresh.symm.trans h.2.2.1) (by decide)
    have reserved : ¬ IsGovProposal final gov target := by
      intro h
      have tag := h.2.2.2
      rw [effect, (createRecordEffect_target ..).2.1] at tag
      exact absurd tag (by decide)
    simp [project, initial, reserved]
  by_cases source : k = payer
  · subst k
    by_cases cost : topUp (c.acctOrEmpty target).lamports rent = 0
    · have same : final.acctOrEmpty payer = c.acctOrEmpty payer := by
        simp [effect, createRecordEffect, dest, cost]
      simp only [project, IsGovProposal, IsRecord, govProposalAt, same]
    · have short : (final.acctOrEmpty payer).data.size = 0 := by
        simp [effect, createRecordEffect, dest, charged cost]
      have initial : ¬ IsGovProposal c gov payer := fun h =>
        absurd ((charged cost).symm.trans h.2.2.1) (by decide)
      have empty : ¬ IsGovProposal final gov payer := fun h =>
        absurd (short.symm.trans h.2.2.1) (by decide)
      simp [project, initial, empty]
  have same : final.acctOrEmpty k = c.acctOrEmpty k := by
    simp [effect, createRecordEffect, dest, source]
  simp only [project, IsGovProposal, IsRecord, govProposalAt, same]

theorem reservation_project {op : UInt8} (d : Attempt dispatch op 0)
    (three : d.metas.length = 3) (ok : d.ok) : project d.pid d.committed = project d.pid d.c := by
  let call : Attempt dispatch op 3 := { d with enough := by omega }
  obtain ⟨_, _, _, _, _, _, _, fresh, _, rent, _, _, _, _, charged, effect⟩ :=
    reservationEffect receiptBound op call three ok
  exact blank_record fresh charged effect

end DecisionGov.History
