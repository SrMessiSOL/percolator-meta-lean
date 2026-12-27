import Percolator.DecisionAudit.Actions
import Percolator.DecisionHandlers

/-! Apply lean-svm's quiet-handler theorem once to all four decision rows. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.GovernanceModule Percolator.GovernanceModule.Decision
open DecisionGov.History

theorem table : decisions = CheckedDispatch.dispatchRows rows Err.invalidInstructionData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

abbrev row {α : Type} {len : UInt64} (op : UInt8) (h : UInt64 → Handler 1 (Fin count) len α Unit) :=
  (op, CheckedDispatch.exactly count (Handler.entry h getClockSlot Err.invalidAccountData)
    Err.invalidArgument) ∈ rows

theorem addRow : row ADD_TARGET addTargetHandler := by
  unfold row
  rw [← handleAdd_eq]
  exact List.Mem.head _

theorem weightRow : row SET_WEIGHT parameterHandler := by
  unfold row
  rw [← handleParameter_eq]
  exact List.Mem.tail _ (List.Mem.head _)

theorem rateRow : row SET_RATE parameterHandler := by
  unfold row
  rw [← handleParameter_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

theorem vetoRow : row VETO revokeHandler := by
  unfold row
  rw [← handleRevoke_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private theorem exactCount {α : Type} {len : UInt64} {op : UInt8}
    {h : UInt64 → Handler 1 (Fin count) len α Unit} (r : row op h) :
    Attempt.Exactly decisions op count :=
  Attempt.exactlyOf (fun d ok => d.ran_routed (Attempt.Routes.of_rows table r) ok)

theorem counts (op : UInt8) (supported : Supported op) : Attempt.Exactly decisions op count := by
  rcases supported with rfl | rfl | rfl | rfl
  · exact exactCount addRow
  · exact exactCount weightRow
  · exact exactCount rateRow
  · exact exactCount vetoRow

def Complete {op : UInt8} (d : Action op) : Prop :=
  (d.ok ↔ d.Allowed) ∧ (d.ok → d.receipt.after = d.expected ∧
    d.receipt.OnlyDataChanges ∧ d.OnlyChanges [d.receipt.key] ∧ d.calls = [])

def Guarded {α : Type} {len : UInt64} (h : Handler 1 (Fin count) len α Unit)
    (x : Call) (slot : UInt64) : Prop :=
  ∃ v, h.toUpdateN.read.eval x = .ok v ∧ (h.compute v slot).eval = .ok ()

theorem complete {op : UInt8} {α : Type} {len : UInt64} (d : Action op)
    (h : UInt64 → Handler 1 (Fin count) len α Unit) (r : row op h)
    (safe : (h d.c.slot).toUpdateN.Safe) (bounded : (h d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ v slot new p, (h d.c.slot).after v slot new p = Pure.pure ())
    (size : UInt64) (specs : (h d.c.slot).specs = decisionSpecs size)
    (apart : (h d.c.slot).distinct = []) (target : (h d.c.slot).targets 0 = receipt)
    (permitted : Guarded (h d.c.slot) d.inputs d.c.slot ↔ Rule op d.inputs d.c.slot)
    (length : Rule op d.inputs d.c.slot → len.toNat ≤ d.ix.size)
    (effect : ∀ v, (h d.c.slot).toUpdateN.read.eval d.inputs = .ok v →
      d.receipt.old.data.size = 144 →
      Percolator.Incentives.GovProposal.readBytes (DslLifecycle.applyWordsBytes d.receipt.old.data
        ((h d.c.slot).fields 0 v d.c.slot ()).words) = d.expected) :
    Complete d := by
  have guard (v : α) := guardedRead_eval_ok_iff (h d.c.slot).specs (h d.c.slot).errAlias
    (h d.c.slot).distinct (h d.c.slot).read d.inputs v
  have meets : d.Meets (h d.c.slot) ↔ d.Allowed := by
    constructor
    · rintro ⟨n, unique, sat, v, ⟨⟩, read, ok⟩
      exact ⟨n, unique, permitted.mp ⟨v, (guard v).mpr ⟨sat, by rw [apart]; exact nofun, read⟩, ok⟩⟩
    · rintro ⟨n, unique, allowed⟩
      obtain ⟨v, checked, ok⟩ := permitted.mpr allowed
      obtain ⟨sat, _, read⟩ := (guard v).mp checked
      exact ⟨n, unique, sat, v, (), read, ok⟩
  have gate := d.quiet_iff h table r safe bounded quiet (by rw [apart]; exact nofun)
  have who : d.ok ↔ d.Allowed :=
    ⟨fun ok => meets.mp (gate.mp ok).2, fun a => gate.mpr ⟨length a.2.2, meets.mpr a⟩⟩
  refine ⟨who, fun ok => ?_⟩
  obtain ⟨_, silent, did⟩ := d.quiet_did h table r safe bounded quiet ok
  obtain ⟨v, checked, computed⟩ := permitted.mpr (who.mp ok).2.2
  obtain ⟨sat, _, read⟩ := (guard v).mp checked
  have wrote := did v () read computed
  simp only [List.ofFn_succ, List.ofFn_zero, target] at wrote
  rw [specs] at sat
  have recSat := receiptSat (size := size) sat
  have live : (d.c.acctOrEmpty (d.key receipt)).lamports ≠ 0 := recSat.lamports rfl
  have small : d.receipt.old.data.size < 2 ^ 64 := by
    have bound := d.fits.2.1 (d.metas[receipt.val]'(Nat.lt_of_lt_of_le receipt.isLt d.enough))
      (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound
  have exactLen : UInt64.ofNat d.receipt.old.data.size = 144 := recSat.exactSize _ rfl
  have full : d.receipt.old.data.size = 144 := by
    rw [← UInt64.toNat_ofNat_of_lt' small, exactLen]
    rfl
  have change := d.newData ok wrote (List.Mem.head _) nofun live Percolator.Incentives.GovProposal.readBytes
  refine ⟨?_, d.onlyData ok wrote (List.Mem.head _) nofun live _,
    d.onlyChanges wrote (fun p listed => ?_) nofun, silent⟩
  · refine (congrArg (fun a : ChainAcct => Percolator.Incentives.GovProposal.readBytes a.data) change).trans ?_
    simp only [TypedRecord.afterWrites_eq]
    exact effect v checked full
  · cases List.mem_singleton.mp listed
    exact List.Mem.head _

end DecisionGov.Promises
