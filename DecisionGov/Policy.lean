import Init

/-! Decision kernel shared by the LeanSVM entrypoint and the proofs.
    Signer, account and stored-message authentication are separate preconditions. -/
set_option autoImplicit false
namespace DecisionGov

/-- v0.6.0 Passed, Squads Approved during CPI, one approved action.
    expiresAt is the first invalid slot, chosen in the voted instruction. -/
@[inline] def permits (result status op : UInt8) (number : UInt32)
    (priorHeader weight slot expiresAt : UInt64) : Bool :=
  result == 2 && status == 3 && op == 1 && number != 0 &&
  priorHeader == 0 && weight <= 10000 && slot < expiresAt

/-- "GVRP", passed=1, action=1, unused target kind and padding=0. -/
abbrev passedWeight : UInt64 := 0x0000010150525647

theorem authorized_fields {r s op : UInt8} {n : UInt32} {h w t e : UInt64}
    (accept : permits r s op n h w t e = true) :
    r = 2 ∧ s = 3 ∧ op = 1 ∧ n ≠ 0 ∧ h = 0 ∧ w ≤ 10000 ∧ t < e := by
  simpa [permits, Bool.and_eq_true, bne_iff_ne, and_assoc] using accept

theorem rejected_cannot_publish (s op : UInt8) (n : UInt32) (h w t e : UInt64) :
    permits 3 s op n h w t e = false := by
  simp [permits]

theorem cannot_publish_twice (r s op : UInt8) (n : UInt32) (w t e : UInt64) :
    permits r s op n passedWeight w t e = false := by
  simp [permits, passedWeight]

theorem no_late_publication (r s op : UInt8) (n : UInt32) (h w t e : UInt64)
    (past : e ≤ t) : permits r s op n h w t e = false := by
  simp [permits, past]


/-- AddTarget, ApplyWeight and ApplyRate share the same market authorization.
    Veto is a later decision on an existing receipt, never a fresh publication. -/
@[inline] def publishable (result status op : UInt8) (number : UInt32)
    (header value now expiresAt : UInt64) : Bool :=
  op <= 2 && permits result status 1 number header value now expiresAt

@[inline] def revocable (result status : UInt8) (number : UInt32)
    (passed kind : UInt8) (prior referenced now expiresAt : UInt64) : Bool :=
  result == 2 && status == 3 && passed == 1 && kind <= 2 && prior != 0 &&
    prior == referenced && prior < number.toUInt64 && now < expiresAt

theorem publication_fields {r s op : UInt8} {n : UInt32} {h v t e : UInt64}
    (ok : publishable r s op n h v t e = true) :
    op ≤ 2 ∧ r = 2 ∧ s = 3 ∧ n ≠ 0 ∧ h = 0 ∧ v ≤ 10000 ∧ t < e := by
  simpa [publishable, permits, Bool.and_eq_true, bne_iff_ne, and_assoc] using ok

theorem veto_fields {r s p k : UInt8} {n : UInt32} {a b t e : UInt64}
    (ok : revocable r s n p k a b t e = true) :
    r = 2 ∧ s = 3 ∧ p = 1 ∧ k ≤ 2 ∧ a ≠ 0 ∧ a = b ∧ a < n.toUInt64 ∧ t < e := by
  simpa [revocable, Bool.and_eq_true, bne_iff_ne, and_assoc] using ok

end DecisionGov
