/-!
A preflight policy for one new DAO, evaluated before signing its first market.
Inputs are raw SPL units from a sealed LP claim and an independent, settled
fee account. Insurance, forecasts and borrowed money have no input here.
The signatures and asset checks belong to the transaction builder.
-/
set_option autoImplicit false
namespace DecisionGov.GenesisLiquidity

structure Funds where
  allocated : Nat
  claimed : Nat
  settled : Nat
  obligations : Nat
  retained : Nat

structure Terms where
  coinPerLot : Nat
  quotePerLot : Nat
  minimumLots : Nat
  maximumLots : Nat

/-- Every funded lot has both assets, stays within the award and leaves
    enough quote for every obligation and the designated reserve. -/
def Allowed (f : Funds) (p : Terms) (k : Nat) : Prop :=
  0 < p.coinPerLot ∧ 0 < p.quotePerLot ∧ 0 < p.minimumLots ∧
  p.minimumLots ≤ k ∧ k ≤ p.maximumLots ∧
  k * p.coinPerLot ≤ f.allocated ∧ k * p.coinPerLot ≤ f.claimed ∧
  f.obligations + f.retained + k * p.quotePerLot ≤ f.settled

def capacity (f : Funds) (p : Terms) : Nat :=
  min p.maximumLots (min (min f.allocated f.claimed / p.coinPerLot)
    ((f.settled - (f.obligations + f.retained)) / p.quotePerLot))

/-- Waiting does not create a proposal or consume the first market. -/
def plan (f : Funds) (p : Terms) : Option Nat :=
  let k := capacity f p
  if 0 < p.coinPerLot ∧ 0 < p.quotePerLot ∧ 0 < p.minimumLots ∧ p.minimumLots ≤ k
  then some k else none

theorem fits (f : Funds) (p : Terms) (k : Nat) :
    Allowed f p k ↔ 0 < p.coinPerLot ∧ 0 < p.quotePerLot ∧
      0 < p.minimumLots ∧ p.minimumLots ≤ k ∧ k ≤ capacity f p := by
  unfold Allowed capacity
  constructor
  · rintro ⟨c, q, m, km, hi, award, held, settled⟩
    exact ⟨c, q, m, km, Nat.le_min.mpr ⟨hi, Nat.le_min.mpr
      ⟨(Nat.le_div_iff_mul_le c).mpr (Nat.le_min.mpr ⟨award, held⟩),
       (Nat.le_div_iff_mul_le q).mpr (by omega)⟩⟩⟩
  · rintro ⟨c, q, m, km, cap⟩
    obtain ⟨hi, rest⟩ := Nat.le_min.mp cap
    obtain ⟨hc, hq⟩ := Nat.le_min.mp rest
    obtain ⟨award, held⟩ := Nat.le_min.mp ((Nat.le_div_iff_mul_le c).mp hc)
    have net := (Nat.le_div_iff_mul_le q).mp hq
    have pos := Nat.mul_pos (Nat.lt_of_lt_of_le m km) q
    exact ⟨c, q, m, km, hi, award, held, by omega⟩

/-- The offer is funded iff at least one permitted size exists. The result
    is the largest permitted whole number of lots. -/
theorem plan_iff (f : Funds) (p : Terms) (k : Nat) :
    plan f p = some k ↔ Allowed f p k ∧ (∀ j, Allowed f p j → j ≤ k) := by
  unfold plan
  dsimp only
  constructor
  · intro r
    split at r
    · rename_i ok
      cases r
      exact ⟨(fits ..).mpr ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, Nat.le_refl _⟩,
        fun j h => ((fits ..).mp h).2.2.2.2⟩
    · cases r
  · rintro ⟨ok, best⟩
    obtain ⟨c, q, m, lo, cap⟩ := (fits ..).mp ok
    have good := Nat.le_trans lo cap
    have other := best _ ((fits ..).mpr ⟨c, q, m, good, Nat.le_refl _⟩)
    rw [ite_eq_left ⟨c, q, m, good⟩, Nat.le_antisymm other cap]

theorem wait_iff (f : Funds) (p : Terms) :
    plan f p = none ↔ ¬ ∃ k, Allowed f p k := by
  constructor
  · rintro wait ⟨k, h⟩
    obtain ⟨c, q, m, lo, cap⟩ := (fits ..).mp h
    unfold plan at wait
    dsimp only at wait
    rw [ite_eq_left ⟨c, q, m, Nat.le_trans lo cap⟩] at wait
    cases wait
  · intro no
    cases got : plan f p with
    | none => rfl
    | some k => exact (no ⟨k, ((plan_iff ..).mp got).1⟩).elim

#guard plan ⟨100, 100, 10, 2, 3⟩ ⟨10, 1, 5, 10⟩ == some 5
#guard plan ⟨100, 100, 9, 2, 3⟩ ⟨10, 1, 5, 10⟩ == none
#guard plan ⟨100, 100, 0, 0, 0⟩ ⟨10, 1, 1, 10⟩ == none
#guard plan ⟨100, 100, 7, 8, 8⟩ ⟨10, 1, 1, 10⟩ == none
#guard plan ⟨100, 49, 10, 0, 0⟩ ⟨10, 1, 5, 10⟩ == none
#guard plan ⟨100, 100, 10, 0, 0⟩ ⟨10, 1, 0, 10⟩ == none
#guard plan ⟨100, 100, 10, 0, 0⟩ ⟨10, 0, 1, 10⟩ == none
#guard plan ⟨60, 100, 20, 0, 0⟩ ⟨10, 1, 1, 9⟩ == some 6
#guard plan ⟨100, 100, 20, 0, 0⟩ ⟨10, 1, 1, 8⟩ == some 8
#guard plan ⟨100, 100, 13, 0, 0⟩ ⟨10, 3, 1, 8⟩ == some 4
end DecisionGov.GenesisLiquidity

open DecisionGov.GenesisLiquidity

def main (args : List String) : IO Unit := do
  let some [allocated, claimed, settled, due, retained, base, quote, low, high] :=
    args.mapM String.toNat? | throw (IO.userError "expected nine raw unit amounts")
  unless args.all (fun s => (s.toNat?.getD (2^64)) < 2^64) do
    throw (IO.userError "amount outside u64")
  match plan ⟨allocated, claimed, settled, due, retained⟩ ⟨base, quote, low, high⟩ with
  | none => IO.println "wait"
  | some k => IO.println s!"{k * base} {k * quote}"
