import DecisionGov.GenesisBallot
import LeanSVM.Verify.DslAuto

/-! Static account access guarantees for tag 3. The cursor, allocation and
    subledger invocation are external to Handler.toUpdateN. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify

theorem allocation_safe (expected : UInt64) : (beforeAllocation expected).toUpdateN.Safe := by
  dsl_safe beforeAllocation expected

theorem allocation_bounded (expected : UInt64) : (beforeAllocation expected).toUpdateN.Bounded := by
  dsl_bounded beforeAllocation expected

theorem castBallot_safe (fresh back : Bool) (nonce expected : UInt64) :
    (castBallot fresh back nonce expected).toUpdateN.Safe := by
  dsl_safe castBallot fresh back nonce expected

theorem castBallot_bounded (fresh back : Bool) (nonce expected : UInt64) :
    (castBallot fresh back nonce expected).toUpdateN.Bounded := by
  dsl_bounded castBallot fresh back nonce expected

theorem legacyBallot_safe (short : Bool) : (legacyBallot short).toUpdateN.Safe := by
  cases short
  · dsl_safe legacyBallot false
  · dsl_safe legacyBallot true

theorem legacyBallot_bounded (short : Bool) : (legacyBallot short).toUpdateN.Bounded := by
  dsl_bounded legacyBallot short

open LeanSVM.Verify.Query in
/-- Whenever the scalar update succeeds, both principal and full-width
    weight equal the old total minus the removed contribution plus the
    live principal. The equations hold over naturals, including word
    carries and borrows. Refresh and retraction use this same function
    once for the proposal and once for the global tally. -/
theorem retally_conserves (total old result : Tally) (amount : UInt64)
    (ok : (retally total old amount).eval = .ok result) :
    result.principal.toNat + old.principal.toNat = total.principal.toNat + amount.toNat ∧
    (result.lo.toNat + 2^64 * result.hi.toNat) + (old.lo.toNat + 2^64 * old.hi.toNat) =
      (total.lo.toNat + 2^64 * total.hi.toNat) + amount.toNat := by
  simp only [retally, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨_, h₁, _, h₂, _, ⟨h₃, h₄⟩, rfl⟩ := ok
  have ha := amount.toNat_lt
  have hb := total.principal.toNat_lt
  have hc := old.principal.toNat_lt
  have hd := total.lo.toNat_lt
  have he := total.hi.toNat_lt
  have hf := old.lo.toNat_lt
  have hg := old.hi.toNat_lt
  have geHi : old.hi.toNat ≤ total.hi.toNat := by
    rcases h₁ with lt | ⟨eq, _⟩
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt)
    · exact Nat.le_of_eq (congrArg UInt64.toNat eq.symm)
  dsimp only
  constructor
  · simp only [UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_add] at h₂ h₄ ⊢
    omega
  · by_cases borrow : total.lo < old.lo <;>
      by_cases carry : total.lo - old.lo + amount < total.lo - old.lo <;>
      simp only [borrow, carry, ite_true, ite_false] at h₃ ⊢ <;>
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub,
        UInt64.toNat_add, UInt64.toNat_zero, UInt64.toNat_one] at h₁ h₃ borrow carry ⊢ <;>
      omega

end DecisionGov.GenesisVote
