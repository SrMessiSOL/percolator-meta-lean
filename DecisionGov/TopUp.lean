import DecisionGov.Bootstrap

/-!
Offline model of a *subsequent* contribution to a live two-sided spot pool.
Only the pinned Futarchy v0.6.0 arithmetic is modeled. A new LP with zero
prior shares is assumed. Ownership and token transfers are tested separately.
-/
set_option autoImplicit false
namespace DecisionGov.TopUp
open Bootstrap

structure Snapshot where
  pool : Pool
  issued : Nat

structure Request where
  quoteIn : Nat
  maxBase : Nat
  minShares : Nat

def proportionalFloor (s : Snapshot) (quoteIn : Nat) : Nat :=
  quoteIn * s.pool.base / s.pool.quote

/-- The pinned code adds one raw base unit even for an exact ratio. -/
def requiredBase (s : Snapshot) (quoteIn : Nat) : Nat :=
  proportionalFloor s quoteIn + 1

def shares (s : Snapshot) (quoteIn : Nat) : Nat :=
  quoteIn * s.issued / s.pool.quote

def next (s : Snapshot) (q : Nat) : Snapshot :=
  ⟨⟨s.pool.base + requiredBase s q, s.pool.quote + q⟩, s.issued + shares s q⟩

def admissible (s : Snapshot) (r : Request) : Bool :=
  let post := next s r.quoteIn
  decide (0 < s.pool.base ∧ 0 < s.pool.quote ∧ 0 < s.issued ∧ 0 < r.quoteIn ∧
    r.maxBase < 2^64 ∧ r.quoteIn * s.issued < 2^128 ∧
    requiredBase s r.quoteIn ≤ r.maxBase ∧ 0 < r.minShares ∧
    r.minShares ≤ shares s r.quoteIn ∧ post.pool.base < 2^64 ∧
    post.pool.quote < 2^64 ∧ post.issued < 2^128)

theorem needs_extra_unit {s : Snapshot} {r : Request} (ok : admissible s r = true) :
    proportionalFloor s r.quoteIn < r.maxBase := by
  unfold admissible at ok
  obtain ⟨_, _, _, _, _, _, h, _⟩ := of_decide_eq_true ok
  exact h

theorem floor_alone_rejected (s : Snapshot) (q minimum : Nat) :
    admissible s ⟨q, proportionalFloor s q, minimum⟩ = false := by
  cases h : admissible s ⟨q, proportionalFloor s q, minimum⟩ with
  | false => rfl
  | true => exact False.elim ((Nat.lt_irrefl _) (needs_extra_unit h))

theorem shares_protected {s : Snapshot} {r : Request} (ok : admissible s r = true) :
    0 < r.minShares ∧ r.minShares ≤ shares s r.quoteIn := by
  unfold admissible at ok
  obtain ⟨_, _, _, _, _, _, _, h, h', _⟩ := of_decide_eq_true ok
  exact ⟨h, h'⟩

private def p : Snapshot := ⟨⟨30000000000, 3000000000⟩, 3000000000000000000⟩
private def q : Nat := 7000000000

#guard requiredBase p q == 70000000001
#guard !admissible p ⟨q, 70000000000, 1⟩
#guard admissible p ⟨q, 70000000001, 7000000000000000000⟩
#guard !admissible p ⟨q, 70000000001, 7000000000000000001⟩
#guard !admissible p ⟨q, 70000000001, 0⟩
#guard !admissible p ⟨0, 1, 1⟩
#guard !admissible ⟨⟨2, 0⟩, 100⟩ ⟨q, 50, 1⟩
#guard !admissible ⟨⟨2^64 - 1, 2⟩, 100⟩ ⟨1, 2^64 - 1, 1⟩
#guard !admissible ⟨⟨2, 10⟩, 2^127⟩ ⟨2, 20, 1⟩
#guard allocation (next p q).pool == ⟨50000000000, 5000000000⟩
#guard residual (next p q).pool == ⟨50000000001, 5000000000⟩
#guard ready (next p q).pool ⟨50000000000, 5000000000, 100000000⟩ 100000000
#guard requiredBase ⟨⟨5, 3⟩, 90⟩ 2 == 4

end DecisionGov.TopUp
