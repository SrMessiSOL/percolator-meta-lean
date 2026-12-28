import Percolator.DecisionAudit.Entry
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.SvmPeel

set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

private theorem reservation {op : UInt8} (d : Attempt dispatch op 0)
    (three : d.metas.length = 3) {post : SvmState}
    (run : reserveReceipt ACC_MEM_LO d.start = .ok () post) :
    op = 4 ∧ d.ix.size = 41 := by
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have valid := validSerializedInput_of_mem_eq same
    (serializeTx_valid_input_of_bounds d.c d.metas d.sg d.ix d.pid d.fits)
  have size : 3 ≤ (txAccSpecs d.c d.metas d.sg).length := by
    rw [txAccSpecs_length, three]
    exact Nat.le_refl _
  unfold reserveReceipt at run
  rw [CheckedDispatch.bind_ok (valid.parse3_valid size)] at run
  dsimp only at run
  obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run
  have run := (SvmPeel.bind_require_ok (SvmPeel.bind_isSigner_ok run)).2
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  have tag := (SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok run)).1
  have read := serializeTx_ix_byte d.c d.metas d.sg d.ix d.pid d.fits.2.2 d.opcode.1
  have small : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  constructor
  · rw [← d.opcode.2, ← read]
    exact beq_iff_eq.mp tag
  · rw [← UInt64.toNat_ofNat_of_lt' small, beq_iff_eq.mp len]
    rfl

theorem route {op : UInt8} (d : Attempt dispatch op 0) {post : SvmState}
    (ran : dispatch ACC_MEM_LO d.start = .ok () post) :
    (d.metas.length = 3 ∧ op = 4 ∧ d.ix.size = 41) ∨
    (d.metas.length ≠ 3 ∧ ∃ checked, authenticate ACC_MEM_LO d.start = .ok () checked ∧
      decisions ACC_MEM_LO checked = .ok () post) := by
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have valid := validSerializedInput_of_mem_eq same
    (serializeTx_valid_input_of_bounds d.c d.metas d.sg d.ix d.pid d.fits)
  have num : d.start.readU64 ACC_MEM_LO = UInt64.ofNat d.metas.length := by
    rw [valid.numAccsEq, txAccSpecs_length]
  have three : d.start.readU64 ACC_MEM_LO = 3 ↔ d.metas.length = 3 := by
    rw [num]
    constructor
    · intro he
      have small : d.metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt d.fits.1 (by decide)
      rw [← UInt64.toNat_ofNat_of_lt' small, he]
      rfl
    · intro he; rw [he]; rfl
  unfold dispatch Input.numAccounts rawLoadU64 at ran
  simp only [Bind.bind, SolanaM.bind, beq_iff_eq] at ran
  split at ran
  · rename_i h
    exact Or.inl ⟨three.mp h, reservation d (three.mp h) ran⟩
  rename_i other
  refine Or.inr ⟨mt three.mpr other, ?_⟩
  unfold SolanaM.bind at ran
  split at ran
  · rename_i a checked auth
    cases a
    exact ⟨checked, auth, ran⟩
  · cases ran

theorem requiresAuthentication : RequiresAuthentication := by
  intro op d ok
  obtain ⟨post, ran, accepted⟩ := ok
  rcases route d ran with reserve | ⟨other, checked, auth, run⟩
  · exact .inl reserve
  · exact .inr ⟨other, checked, post, auth, run, accepted⟩

end DecisionGov.Promises
