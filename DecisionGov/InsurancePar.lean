import DecisionGov.Subledger

/-!
Natural-number equations for the at-par branch of InsurancePoolProgram.flow.
The pool holds one live asset with no encumbrances. The two remaining budgets
are floor(total / 2) and its complement. Generation and scale are zero.
This is the balanced special case of the live-budget calculations.

These statements concern integer amounts, including the two-word share
calculation. They assume valid accounts and successful transfers. They do not
verify CPI execution, the compiler, or pricing after a loss or surplus.
-/
set_option autoImplicit false
namespace DecisionGov.InsurancePar
open Accounting

/-- Tag 4 credits the increase in the long budget and sends the rest to short. -/
def credit (total qty : Nat) : Nat := (total + qty) / 2 - total / 2

/-- Tag 5 or 13 consumes long before short. If a short debit is needed,
    restore the entire new long budget after the gross withdrawal. -/
def restore (total qty : Nat) : Nat :=
  if total / 2 - (total - qty) / 2 == qty then 0 else (total - qty) / 2

def gross (total qty : Nat) : Nat := qty + restore total qty

theorem deposit_balanced (total qty : Nat) :
    let c := credit total qty
    c ≤ qty ∧ c + (qty - c) = qty ∧
    total / 2 + c = (total + qty) / 2 ∧
    total - total / 2 + (qty - c) = total + qty - (total + qty) / 2 := by
  simp only [credit]
  omega

theorem deposit_delta (total qty : Nat) :
    Subledger.insuranceDepositDomainDelta (balancedInsuranceDomains total) qty =
      ⟨credit total qty, qty - credit total qty⟩ := by
  have h : total / 2 ≤ total - total / 2 := by omega
  unfold Subledger.insuranceDepositDomainDelta
  dsimp only [balancedInsuranceDomains, credit]
  erw [ite_eq_left h, Domains.mk.injEq]
  omega

theorem deposit_inventory (wallet holding vault total qty : Nat) (funded : qty ≤ wallet) :
    wallet - qty + (vault + qty) = wallet + vault ∧
    holding + qty - credit total qty - (qty - credit total qty) = holding := by
  have := deposit_balanced total qty
  omega

theorem withdraw_net (total qty : Nat) (available : qty ≤ total) :
    gross total qty ≤ total ∧ restore total qty ≤ gross total qty ∧
    gross total qty - restore total qty = qty := by
  simp only [gross, restore]
  split <;> omega

theorem withdraw_balanced (total qty : Nat) (available : qty ≤ total) :
    let debitLong := min (gross total qty) (total / 2)
    let debitShort := gross total qty - debitLong
    debitShort ≤ total - total / 2 ∧
    total / 2 - debitLong + restore total qty = (total - qty) / 2 ∧
    total - total / 2 - debitShort = total - qty - (total - qty) / 2 := by
  simp only [gross, restore, beq_iff_eq]
  split <;> omega

theorem withdraw_delta (total qty : Nat) (available : qty ≤ total) :
    Subledger.insuranceWithdrawDomainDelta (balancedInsuranceDomains total) qty =
      ⟨total / 2 - (total - qty) / 2, total - total / 2 - (total - qty - (total - qty) / 2)⟩ := by
  unfold Subledger.insuranceWithdrawDomainDelta
  dsimp only [balancedInsuranceDomains]
  by_cases h : total / 2 ≥ total - total / 2
  · erw [ite_eq_left h, Domains.mk.injEq]
    omega
  · erw [ite_eq_right h, Domains.mk.injEq]
    omega

theorem withdraw_inventory (wallet holding vault total qty : Nat)
    (available : qty ≤ total) (funded : gross total qty ≤ vault) :
    wallet + qty + (vault - gross total qty + restore total qty) = wallet + vault ∧
    holding + gross total qty - restore total qty - qty = holding := by
  have := withdraw_net total qty available
  omega

/-- At par the general accounting predicate accepts the exact planned CPI amounts. -/
theorem withdrawal_settles (total qty : Nat) (available : qty ≤ total) :
    let l := total / 2
    let s := total - l
    let b : InsuranceAssetBalance := ⟨⟨⟨l,l⟩, ⟨s,s⟩⟩, total, total⟩
    settles b qty (balancedInsuranceDomains (total - qty))
      ⟨gross total qty, ⟨restore total qty,0⟩⟩ = true := by
  have net := withdraw_net total qty available
  have bal := withdraw_balanced total qty available
  have cap : min total (total / 2) = total / 2 := by omega
  simp only [settles, balancedInsuranceDomains, cap]
  apply decide_eq_true
  omega

/-- The constant offset is the generation-zero virtual share balance. -/
def shares (amount : Nat) : Nat := amount * 1000000

theorem virtual_ratio (total : Nat) :
    (shares total + Insurance.virtualShares 0) / (total + 1) = 1000000 := by
  change (total * 1000000 + 1000000) / (total + 1) = 1000000
  rw [← Nat.succ_mul]
  exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)

theorem mint_at_par (total qty : Nat) :
    qty * (shares total + Insurance.virtualShares 0) / (total + 1) = shares qty := by
  change qty * (total * 1000000 + 1000000) / (total + 1) = qty * 1000000
  rw [← Nat.succ_mul, Nat.mul_comm (total + 1), ← Nat.mul_assoc]
  exact Nat.mul_div_cancel _ (Nat.succ_pos _)

theorem redeem_at_par (total qty : Nat) :
    Insurance.redeem (shares qty) total (shares total) (Insurance.virtualShares 0) = qty := by
  change qty * 1000000 * (total + 1) / (total * 1000000 + 1000000) = qty
  rw [← Nat.succ_mul, Nat.mul_assoc, Nat.mul_comm 1000000]
  exact Nat.mul_div_cancel _ (Nat.mul_pos (Nat.succ_pos _) (by decide))

theorem shares_conserved (total principal qty : Nat) (owned : qty ≤ principal)
    (bound : principal ≤ total) :
    shares (total + qty) = shares total + shares qty ∧
    shares (principal + qty) = shares principal + shares qty ∧
    shares (total - qty) + shares qty = shares total ∧
    shares (principal - qty) + shares qty = shares principal := by
  unfold shares
  omega

/-- Mathematical form of shareHi. The low 32 bits supply a carry into
    the high limb. Both intermediate products and the sum fit UInt64. -/
def highWord (amount : Nat) : Nat :=
  ((amount / 2^32) * 1000000 + (amount % 2^32) * 1000000 / 2^32) / 2^32

theorem share_limbs (amount : Nat) (inRange : amount < 2^64) :
    (amount % 2^32) * 1000000 < 2^64 ∧
    (amount / 2^32) * 1000000 + (amount % 2^32) * 1000000 / 2^32 < 2^64 ∧
    shares amount % 2^64 + 2^64 * highWord amount = shares amount := by
  unfold shares highWord
  omega

end DecisionGov.InsurancePar
