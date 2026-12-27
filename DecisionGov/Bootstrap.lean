import Init

/-!
Optional, off-chain liquidity check before asking MetaDAO to launch.
Only actual spot reserves count. No claims on the insurance principal,
unsettled buybacks, or promised liquidity are represented here.
-/
set_option autoImplicit false
namespace DecisionGov.Bootstrap

structure Pool where
  base : Nat
  quote : Nat
  deriving BEq

structure Requirements where
  minBase : Nat
  minQuote : Nat
  minStake : Nat

def allocation (p : Pool) : Pool := ⟨p.base / 2, p.quote / 2⟩

/-- One underlying allocation backs complementary outcomes. It is never
    counted twice in the spot budget. All values are in token base units. -/
def residual (p : Pool) : Pool :=
  ⟨p.base - (allocation p).base, p.quote - (allocation p).quote⟩

def shortfall (p : Pool) (r : Requirements) : Pool :=
  ⟨2 * max 1 r.minBase - p.base, 2 * max 1 r.minQuote - p.quote⟩

/-- Conservative local policy. Even a DAO configured with zero minima
    must have both conditional reserves positive. -/
def ready (p : Pool) (r : Requirements) (stake : Nat) : Bool :=
  decide (p.base < 2^64 ∧ p.quote < 2^64 ∧ stake < 2^64 ∧
    stake ≥ r.minStake ∧ (allocation p).base ≥ max 1 r.minBase ∧
    (allocation p).quote ≥ max 1 r.minQuote)

theorem ready_has_both_sides {p : Pool} {r : Requirements} {stake : Nat}
    (ok : ready p r stake = true) :
    0 < (allocation p).base ∧ 0 < (allocation p).quote := by
  unfold ready at ok
  obtain ⟨_, _, _, _, b, q⟩ := of_decide_eq_true ok
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) b, Nat.le_trans (Nat.le_max_left _ _) q⟩

theorem conserved (p : Pool) :
    (residual p).base + (allocation p).base = p.base ∧
    (residual p).quote + (allocation p).quote = p.quote := by
  exact ⟨Nat.sub_add_cancel (Nat.div_le_self p.base 2),
    Nat.sub_add_cancel (Nat.div_le_self p.quote 2)⟩

#guard !ready ⟨0, 0⟩ ⟨0, 0, 0⟩ 0
#guard !ready ⟨1000, 0⟩ ⟨1, 0, 0⟩ 0
#guard !ready ⟨0, 1000⟩ ⟨0, 1, 0⟩ 0
#guard !ready ⟨19, 200⟩ ⟨10, 100, 5⟩ 5
#guard !ready ⟨20, 200⟩ ⟨10, 100, 5⟩ 4
#guard ready ⟨20, 200⟩ ⟨10, 100, 5⟩ 5
#guard shortfall ⟨13, 190⟩ ⟨10, 100, 5⟩ == ⟨7, 10⟩
#guard residual ⟨21, 201⟩ == ⟨11, 101⟩
#guard !ready ⟨2^64, 40⟩ ⟨1, 1, 0⟩ 0

end DecisionGov.Bootstrap
