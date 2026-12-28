import Percolator.DecisionTheorems.Live
import Percolator.DecisionTheorems.ReserveHistory

/-! The proposal view through external instructions, reservations and account cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace DecisionGov.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslCreateRecord
open Percolator.GovernanceModule Percolator.Incentives DecisionGov.Promises

/-- The proposal header without testing the balance. -/
private def tagged (pid : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = pid ∧ a.data.size = Percolator.Incentives.GovProposal.size.toNat ∧ byteArrayReadU32 a.data 0 = PROPOSAL

/-- A program can assign an account to the adapter only with zeroed data.
    Existing adapter accounts may be credited but keep their owner and bytes. -/
private theorem other_records {dep : Deployment} {c c' : Chain} {p : Pubkey}
    (gov : dep.progId ≠ systemProgId) (step : EntryStep dep c (.other p) c')
    (live : ReceiptsLive dep.progId c) (k : Pubkey)
    (seen : tagged dep.progId (c.acctOrEmpty k) ∨ tagged dep.progId (c'.acctOrEmpty k)) :
    IsGovProposal c dep.progId k ∧ IsGovProposal c' dep.progId k ∧
    govProposalAt c' k = govProposalAt c k := by
  cases step with
  | other foreign rules _ =>
    by_cases mine : (c.acctOrEmpty k).owner = dep.progId
    · cases get : c.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, get] at mine
        exact absurd mine.symm gov
      | some a =>
        have was : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [was] at mine
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a get (fun eq => foreign (eq.symm.trans mine))
        have updated : c'.acctOrEmpty k = {a with lamports := lam} := by
          simp only [Chain.acctOrEmpty, now]
        have valid : tagged dep.progId a := by
          rw [was, updated] at seen
          exact seen.elim id (fun h => h)
        have paid : a.lamports ≠ 0 := by
          rw [← was]
          apply live
          all_goals rw [was]
          · exact mine
          · exact valid.2.1
          · exact valid.2.2
        have kept : lam ≠ 0 := by
          intro zero
          have none_ : lam.toNat = 0 := congrArg UInt64.toNat zero
          exact paid (UInt64.toNat_inj.mp (Nat.le_zero.mp (none_ ▸ more)))
        unfold IsGovProposal govProposalAt
        rw [was, updated]
        exact ⟨⟨paid, valid⟩, ⟨kept, valid⟩, rfl⟩
    · obtain ⟨owned, size, magic⟩ := seen.resolve_left (fun h => mine h.1)
      cases get : c'.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, get] at owned
        exact absurd owned.symm gov
      | some a =>
        have atKey : c'.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [atKey] at owned size magic
        have before : c.accts k = none ∨ ∃ b, c.accts k = some b ∧ b.owner ≠ dep.progId := by
          cases had : c.accts k with
          | none => exact .inl rfl
          | some b => exact .inr ⟨b, rfl, by simpa only [Chain.acctOrEmpty, had] using mine⟩
        have blank := rules.assignZeroInit dep.progId k a (Ne.symm foreign) before get owned
        have first : byteArrayReadU32 a.data 0 = 0 := by
          unfold byteArrayReadU32
          simp only [blank 0 (by rw [size]; decide), blank 1 (by rw [size]; decide),
            blank 2 (by rw [size]; decide), blank 3 (by rw [size]; decide), Nat.zero_add]
          rfl
        exact absurd (first.symm.trans magic) (by decide)

theorem other_project {dep : Deployment} {c c' : Chain} {p : Pubkey}
    (gov : dep.progId ≠ systemProgId) (step : EntryStep dep c (.other p) c')
    (live : ReceiptsLive dep.progId c) :
    project dep.progId c' = project dep.progId c ∧ ReceiptsLive dep.progId c' := by
  constructor
  · funext k
    by_cases old : IsGovProposal c dep.progId k
    · obtain ⟨_, present, same⟩ := other_records gov step live k (.inl old.2)
      simp [project, old, present, same]
    · have absent : ¬ IsGovProposal c' dep.progId k :=
        fun new => old (other_records gov step live k (.inr new.2)).1
      simp [project, old, absent]
  · intro k owned size magic
    exact (other_records gov step live k (.inr ⟨owned, size, magic⟩)).2.1.1

theorem reap_project (gov : Pubkey) (c : Chain) :
    project gov (reapZeroLamportAccounts c) = project gov c := by
  funext k
  cases get : c.accts k with
  | none => simp only [project, IsGovProposal, IsRecord, govProposalAt, Chain.acctOrEmpty,
      reapZeroLamportAccounts, get]
  | some a =>
    by_cases empty : a.lamports = 0
    · have gone := reapZeroLamportAccounts_accts_none_of_zero get empty
      simp [project, IsGovProposal, IsRecord, Chain.acctOrEmpty, gone, get, empty]
    · have kept := reapZeroLamportAccounts_accts_some.mpr ⟨get, empty⟩
      simp only [project, IsGovProposal, IsRecord, govProposalAt, Chain.acctOrEmpty, kept, get]

private theorem create_live {gov payer target : Pubkey} {rent : UInt64} {c final : Chain}
    (live : ReceiptsLive gov c)
    (charged : topUp (c.acctOrEmpty target).lamports rent ≠ 0 → (c.acctOrEmpty payer).data.size = 0)
    (effect : final.acctOrEmpty = createRecordEffect c gov payer target rent 144 []) :
    ReceiptsLive gov final := by
  intro k owned size magic
  by_cases dest : k = target
  · subst k
    rw [effect, (createRecordEffect_target ..).2.1] at magic
    exact absurd magic (by decide)
  have same : final.acctOrEmpty k = c.acctOrEmpty k := by
    by_cases source : k = payer
    · subst k
      by_cases cost : topUp (c.acctOrEmpty target).lamports rent = 0
      · simp [effect, createRecordEffect, dest, cost]
      · have short : (final.acctOrEmpty payer).data.size = 0 := by
          simp [effect, createRecordEffect, dest, charged cost]
        exact absurd (short.symm.trans size) (by decide)
    · simp [effect, createRecordEffect, dest, source]
  rw [same] at owned size magic ⊢
  exact live k owned size magic

theorem reservation_live {op : UInt8} (d : Attempt dispatch op 0)
    (three : d.metas.length = 3) (ok : d.ok) (live : ReceiptsLive d.pid d.c) :
    ReceiptsLive d.pid d.committed := by
  let call : Attempt dispatch op 3 := { d with enough := by omega }
  obtain ⟨_, _, _, _, _, _, _, _, _, rent, _, _, _, _, charged, effect⟩ :=
    reservationEffect receiptBound op call three ok
  exact create_live live charged effect

end DecisionGov.History
