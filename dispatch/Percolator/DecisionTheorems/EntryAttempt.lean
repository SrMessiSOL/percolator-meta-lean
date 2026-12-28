import Percolator.GovernanceModule
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.SvmPeel

/-! Successful governance entries have an opcode, as required by `Attempt.ofStep`. -/
set_option autoImplicit false
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

private theorem rejects_empty {s post : SvmState} {specs : List SerializedAccSpec}
    (valid : ValidSerializedInput s ACC_MEM_LO specs 0)
    (run : dispatch ACC_MEM_LO s = .ok () post) : False := by
  unfold dispatch Input.numAccounts rawLoadU64 at run
  simp only [Bind.bind, SolanaM.bind] at run
  split at run
  · unfold reserveReceipt at run
    obtain ⟨⟨p,r,sys,ix,pid⟩, u, parsed, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := valid.parse3_ok parsed
    dsimp only at run
    iterate 3 obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run
    have run := (SvmPeel.bind_require_ok (SvmPeel.bind_isSigner_ok run)).2
    have len := (SvmPeel.bind_require_ok run).1
    contradiction
  unfold SolanaM.bind at run
  split at run
  · rename_i a checked auth
    cases a
    unfold authenticate at auth
    obtain ⟨⟨v,e,f,a,tx,p,ix,prog⟩, u, parsed, auth⟩ := (bind_ok_iff ..).mp auth
    obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := valid.parse6_ok parsed
    dsimp only at auth
    iterate 6 obtain ⟨_, _, auth⟩ := SvmPeel.bind_pureM_ok auth
    iterate 4 have auth := (SvmPeel.bind_require_ok (SvmPeel.bind_dataLen_ok auth)).2
    have auth := (SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok auth)).2
    have len := (SvmPeel.bind_require_ok auth).1
    contradiction
  · cases run

theorem ours_attempt {dep : Deployment} {c c' : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (entry : dep.entrypoint = dispatch) (step : EntryStep dep c (.ours ms sg ix calls) c') :
    ∃ op : UInt8, ∃ d : Attempt dispatch op 0, d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ d.ok := by
  have data : 0 < ix.size := by
    apply Nat.pos_of_ne_zero
    intro empty
    obtain ⟨bounds, s, post, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := step.ranCalling
    have valid := validSerializedInput_of_mem_eq same
      (serializeTx_valid_input_of_bounds c ms sg ix dep.progId bounds)
    rw [entry] at run
    rw [empty] at valid
    exact rejects_empty valid run
  have attempt := Attempt.ofStep step data
  rw [entry] at attempt
  obtain ⟨d, chain, pid, _, _, _, ok, committed, _⟩ := attempt
  exact ⟨_, d, pid, chain, committed, ok⟩

end DecisionGov.History
