import Percolator.DecisionAudit.Entry
import LeanSVM.Verify.ExactAccounts

set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

theorem requiresAuthentication : RequiresAuthentication := by
  intro op d other ok
  obtain ⟨post, ran, accepted⟩ := ok
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have valid := validSerializedInput_of_mem_eq same
    (serializeTx_valid_input_of_bounds d.c d.metas d.sg d.ix d.pid d.fits)
  have num : d.start.readU64 ACC_MEM_LO = UInt64.ofNat d.metas.length := by
    rw [valid.numAccsEq, txAccSpecs_length]
  have notThree : UInt64.ofNat d.metas.length ≠ 3 := by
    intro he
    apply other
    have small : d.metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt d.fits.1 (by decide)
    rw [← UInt64.toNat_ofNat_of_lt' small, he]
    rfl
  unfold dispatch Input.numAccounts rawLoadU64 at ran
  simp only [Bind.bind, SolanaM.bind, beq_iff_eq] at ran
  split at ran
  · rename_i h
    exact False.elim (notThree (num.symm.trans h))
  unfold SolanaM.bind at ran
  split at ran
  · rename_i a checked auth
    cases a
    exact ⟨checked, post, auth, ran, accepted⟩
  · cases ran

end DecisionGov.Promises
