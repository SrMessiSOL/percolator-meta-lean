import Percolator.DecisionEffects
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionStepFacts

/-!
The successful handler queries bind the decision and the old proposal to
the accounts seen before the instruction. The canonical receipt address
check is separate and is stated on the raw market account.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace DecisionGov.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler Percolator.Incentives
open Percolator.GovernanceModule (DecisionData VetoData NewTarget
  addTargetHandler parameterHandler revokeHandler decisionSpecs readDecision)
open Percolator.GovernanceModule.Decision (count receipt market)

variable {x : Query.Inputs (Fin count)} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
  {ix : ByteArray} {gov : Pubkey} {slot : UInt64} {address : Address}

/-- Select the actual receipt spec shared by all three handlers. -/
abbrev receiptSpec := ((revokeHandler 0).specs[receipt.val]'receipt.isLt).2

theorem receiptSat {size : UInt64} (sat : ∀ p ∈ decisionSpecs size, p.2.Sat x p.1) :
    receiptSpec.Sat x receipt :=
  sat _ (List.getElem_mem (show receipt.val < (decisionSpecs size).length from receipt.isLt))

set_option maxRecDepth 4096 in
/-- The shared query takes the DAO and number from the market and the
    previous header from the receipt, independently of the instruction. -/
private theorem readFacts {l : Nat} {d : DecisionData} (saw : Saw x c ms sg ix gov)
    (read : (@readDecision l).eval x = .ok d) :
    d.dao = byteArrayReadPubkey (c.acctOrEmpty (x.key market)).data 117 ∧
    d.number = byteArrayReadU32 (c.acctOrEmpty (x.key market)).data 8 ∧
    d.previous = byteArrayReadU64 (c.acctOrEmpty (x.key receipt)).data 0 := by
  rw [← saw.acct market, ← saw.acct receipt]
  dsl_unpack readDecision at read
  grind only

/-- The pre-handler address check on the market bytes. -/
def MarketKey (address : Address) (c : Chain) (x : Query.Inputs (Fin count)) : Prop :=
  x.key receipt = address (byteArrayReadPubkey (c.acctOrEmpty (x.key market)).data 117)
    (byteArrayReadU32 (c.acctOrEmpty (x.key market)).data 8).toUInt64

private theorem publishInput {l : Nat} {d : DecisionData} (saw : Saw x c ms sg ix gov)
    (read : (@readDecision l).eval x = .ok d) (key : MarketKey address c x) :
    PublishInput address c (x.key receipt) d := by
  obtain ⟨dao, num, prev⟩ := readFacts saw read
  refine ⟨?_, prev⟩
  rw [dao, num]
  exact key

theorem targetInput {t : NewTarget} (saw : Saw x c ms sg ix gov)
    (read : (addTargetHandler slot).read.eval x = .ok t) (key : MarketKey address c x) :
    PublishInput address c (x.key receipt) t.decision := by
  dsl_unpack addTargetHandler at read
  obtain ⟨_, shared, guards⟩ := read
  have := publishInput saw shared key
  grind only

theorem parameterInput {d : DecisionData} (saw : Saw x c ms sg ix gov)
    (read : (parameterHandler slot).read.eval x = .ok d) (key : MarketKey address c x) :
    PublishInput address c (x.key receipt) d := by
  dsl_unpack parameterHandler at read
  obtain ⟨_, shared, guards⟩ := read
  have := publishInput saw shared key
  grind only

/-- The checked account and the veto's decoded prior id, status and kind
    all refer to the same pre-instruction receipt. -/
theorem vetoInput {v : VetoData} (saw : Saw x c ms sg ix gov)
    (sat : ∀ p ∈ (revokeHandler slot).specs, p.2.Sat x p.1)
    (read : (revokeHandler slot).read.eval x = .ok v)
    (size : (c.acctOrEmpty (x.key receipt)).data.size = 144) :
    VetoInput gov (x.key receipt) c v := by
  dsl_unpack revokeHandler at read
  obtain ⟨_, shared, _, _, magic, _, _, rfl⟩ := read
  obtain ⟨_, _, seen, owner, live⟩ := saw.account (receiptSat (size := 391) sat) rfl
  rw [← seen, saw.acct] at owner live
  rw [saw.acct] at magic
  refine ⟨⟨live, owner, size, magic⟩, (readFacts saw shared).2.2, ?_, ?_, ?_⟩ <;>
    rw [saw.acct] <;> rfl

#print axioms targetInput
#print axioms parameterInput
#print axioms vetoInput

end DecisionGov.History
