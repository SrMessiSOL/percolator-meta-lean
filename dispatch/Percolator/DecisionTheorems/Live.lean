import Percolator.DecisionContract

/-! Even within a transaction, a proposal record cannot lie dormant at
    zero lamports and then become visible again after an external payment. -/
set_option autoImplicit false
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.Incentives

def ReceiptsLive (pid : Pubkey) (c : Chain) : Prop :=
  ∀ k, (c.acctOrEmpty k).owner = pid →
    (c.acctOrEmpty k).data.size = GovProposal.size.toNat →
    byteArrayReadU32 (c.acctOrEmpty k).data 0 = PROPOSAL →
    (c.acctOrEmpty k).lamports ≠ 0

theorem receipts_live {gov : Pubkey} {c : Chain} (live : LiveChain c) : ReceiptsLive gov c := by
  intro k _ size _
  cases found : c.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, found] at size
    exact absurd size (by decide)
  | some a =>
    simp only [Chain.acctOrEmpty, found]
    exact live k a found

end DecisionGov.History
