import Percolator.DecisionAudit.History
import Percolator.DecisionTheorems.Entry
import Percolator.DecisionTheorems.EntryAttempt
import Percolator.DecisionTheorems.Calls
import Percolator.DecisionTheorems.CanonicalHistory
import Percolator.DecisionTheorems.StackValid
import Percolator.DecisionTheorems.OtherHistory
import Percolator.DecisionTheorems.ReserveHistory

/-! Derive the consumer contract from the deployed entrypoint. Neither
    address checks nor receipt preservation are premises of the promise. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Incentives DecisionGov.Promises

private theorem checked_frame {op : UInt8} (d : Attempt dispatch op 0) {t : SvmState}
    (auth : authenticate ACC_MEM_LO d.start = .ok () t) :
    MemStackOr (serializeTx d.c d.metas d.sg d.ix d.pid) t (fun _ => False) := by
  have mem := (authenticationFrame op d t auth).2.1
  intro p outside
  apply mem
  intro scratch
  have high : (STACK_MEM_HI - 320).toNat + (320 : UInt64).toNat = STACK_MEM_HI.toNat := by decide
  exact outside (.inl (lt_of_lt_of_eq scratch.2 high))

/-- A committed call either reserves a blank receipt, executes a checked
    Handler, or was refused and left the chain unchanged. -/
theorem dispatch_step {op : UInt8} (d : Attempt dispatch op 0) (live : ReceiptsLive d.pid d.c) :
    Step (canonicalAddress d.pid) (project d.pid d.c) (project d.pid d.committed) ∧
    ReceiptsLive d.pid d.committed := by
  by_cases ok : d.ok
  · obtain ⟨post, ran, accepted⟩ := ok
    rcases route d ran with ⟨three, _⟩ | ⟨_, t, auth, run⟩
    · have success : d.ok := ⟨post, ran, accepted⟩
      refine ⟨?_, reservation_live d three success live⟩
      rw [reservation_project d three success]
      exact .unchanged _
    obtain ⟨sp, _, slot, _, record⟩ := authenticationFrame op d t auth
    have frame := checked_frame d auth
    rw [table] at run
    have row : GuardedRow (CheckedDispatch.dispatchRows rows Err.invalidInstructionData)
        d.c d.metas d.sg d.ix d.pid (commitIx d.c d.metas d.sg post) post.cpiCalls :=
      ⟨t, post, valid_of_stack d.fits frame, frame, by unfold MathSpecs.StackRoom; rw [sp]; decide,
        by rw [sp]; decide, slot, record.calls, run, rfl, rfl⟩
    have effect := guardedStep d.fits (checked_of_auth d auth) row
    unfold Attempt.committed
    rw [d.result_of_run ran accepted]
    exact ⟨effect.1, effect.2.2 live⟩
  · unfold Attempt.committed
    split
    · next post is => exact absurd (d.ok_iff_result.mpr ⟨post, is⟩) ok
    · exact ⟨.unchanged _, live⟩

theorem after_step {op : UInt8} (d : Attempt dispatch op 0) (live : ReceiptsLive d.pid d.c) :
    Step (canonicalAddress d.pid) (project d.pid d.c) (project d.pid d.after) := by
  rw [project_after_committed]
  exact (dispatch_step d live).1

private theorem entry_step {dep : Deployment} (entry : dep.entrypoint = dispatch)
    (gov : dep.progId ≠ systemProgId) {a b : Chain} {e : TxEntry}
    (step : EntryStep dep a e b) (live : ReceiptsLive dep.progId a) :
    Step (canonicalAddress dep.progId) (project dep.progId a) (project dep.progId b) ∧
    ReceiptsLive dep.progId b := by
  cases e with
  | ours ms sg ix calls =>
    obtain ⟨_, d, pid, first, last, _⟩ := ours_attempt entry step
    rw [← pid, ← first, ← last]
    rw [← pid, ← first] at live
    exact dispatch_step d live
  | other p =>
    obtain ⟨same, kept⟩ := other_project gov step live
    rw [same]
    exact ⟨.unchanged _, kept⟩

private theorem project_same {a b : Chain} (gov : Pubkey) (accts : b.accts = a.accts) :
    project gov b = project gov a := by
  funext k
  have same : b.acctOrEmpty k = a.acctOrEmpty k := by unfold Chain.acctOrEmpty; rw [accts]
  unfold project IsGovProposal IsRecord govProposalAt
  simp only [same]

private theorem through_path {dep : Deployment} (entry : dep.entrypoint = dispatch)
    (gov : dep.progId ≠ systemProgId) {a b : Chain} {es : List TxEntry} {initial : Book}
    (path : HistoryPath (EntryStep dep) a es b)
    (live : ReceiptsLive dep.progId a)
    (prior : Leads (canonicalAddress dep.progId) initial (project dep.progId a)) :
    Leads (canonicalAddress dep.progId) initial (project dep.progId b) ∧ ReceiptsLive dep.progId b := by
  induction path with
  | nil => exact ⟨prior, live⟩
  | entry step _ ih =>
    obtain ⟨move, kept⟩ := entry_step entry gov step live
    exact ih kept (.next prior move)
  | reap _ ih =>
    apply ih (receipts_live (reapZeroLamportAccounts_live _))
    rw [reap_project]
    exact prior
  | time _ accts _ ih =>
    apply ih
    · unfold ReceiptsLive Chain.acctOrEmpty at live ⊢
      rwa [accts]
    · rwa [project_same _ accts]

theorem dispatchGovernanceKeeps : GovernanceHistory := by
  intro dep c reached es later path
  obtain ⟨entry, gov, start, _, fresh, pre⟩ := reached
  have empty : project dep.progId start = (fun _ => none) := by
    funext k
    have absent : ¬ IsGovProposal start dep.progId k := fun h => fresh.unowned k h.2.1
    simp [project, absent]
  have initial : Reached (canonicalAddress dep.progId) (project dep.progId start) := by
    rw [empty]
    exact .refl _
  obtain ⟨prior, live⟩ := through_path entry gov pre (receipts_live fresh.funded) initial
  exact governanceKeeps prior (through_path entry gov path live (.refl _)).1

end DecisionGov.History
