import Init

/-!
Scalar receipt model of aeyakovenko/percolator-lean@8504f03c9fceba94c1f2bf6dcb0d2b74b3236329,
Percolator/Insurance/Impl/{Layout,Deposit,Request,Withdraw,Forfeit}.lean.
One receipt and its pool, in raw units. The caller supplies authenticated market
observations, account identity, signatures, active status for deposits and slots.
Balances reflect successful Core calls. No CPI or token transfers run here.
-/
set_option autoImplicit false

namespace DecisionGov.Receipt

def locked : Nat := 1_000
def maxWord : Nat := 2^64 - 1

structure State where
  buffer : Bool := false
  cash : Nat := 0
  fronted : Nat := 0
  total : Nat := 0
  held : Nat := 0
  minShares : Nat := 0
  lastDeposit : Nat := 0
  cooldown : Nat := 0
  delay : Nat := 0
  requested : Nat := 0
  unlockSlot : Nat := 0
  limit : Nat := 0
  deriving Repr, BEq

structure Exit where
  payout : Nat
  next : State
  deriving Repr, BEq

private def fits (s : State) (slot : Nat) : Bool :=
  s.cooldown ≤ 1_512_000 && s.delay ≤ 1_512_000 &&
    [s.cash, s.fronted, s.total, s.held, s.minShares, s.lastDeposit, s.requested,
     s.unlockSlot, s.limit, slot].all (· ≤ maxWord)

/-- Requests and forfeitures count insurance lent to winners. Withdrawals use liquid cash. -/
def money (s : State) : Nat :=
  if s.buffer then s.cash else min maxWord (s.cash + s.fronted)

/-- First issuance locks 1,000 shares and includes pre-existing cash in the total.
    The threshold on later issuance uses integer division just as in depositPrice. -/
def deposit (s : State) (slot amount least : Nat) : Option State :=
  let minted := if s.total = 0 then amount - locked else amount * s.total / s.cash
  let total := if s.total = 0 then s.cash + amount else s.total + minted
  let held := s.held + minted
  if fits s slot ∧ (s.buffer ∨ s.fronted = 0) ∧ 0 < amount ∧
      (s.total = 0 ∨ (0 < s.cash ∧ s.total / locked ≤ s.cash)) ∧
      0 < minted ∧ least ≤ minted ∧ total ≤ maxWord ∧ held ≤ maxWord ∧
      s.cash + amount ≤ maxWord then
    some { s with
      cash := s.cash + amount, total, held, lastDeposit := slot,
      minShares := if s.held = 0 then held else min s.minShares held }
  else none

def request (s : State) (slot shares : Nat) : Option State :=
  let limit := shares * money s / s.total
  if fits s slot ∧ 0 < s.delay ∧ s.requested = 0 ∧ 0 < shares ∧ shares ≤ s.held ∧
      0 < s.total ∧ 0 < limit ∧ limit ≤ maxWord ∧ slot + s.delay ≤ maxWord then
    some { s with requested := shares, unlockSlot := slot + s.delay, limit }
  else none

def part (s : State) (shares : Nat) : Nat := shares * s.cash / s.total

def most (s : State) (shares : Nat) : Nat :=
  if s.delay = 0 then part s shares else shares * s.limit / s.requested

def price (s : State) (shares : Nat) : Nat := min (part s shares) (most s shares)

/-- A partial delayed exit consumes its pro rata cap even if losses reduce the payout. -/
private def afterExit (s : State) (shares : Nat) : State :=
  let left := if s.delay = 0 then s.requested else s.requested - shares
  let gone := s.delay ≠ 0 ∧ left = 0
  { s with
    cash := s.cash - price s shares, total := s.total - shares,
    held := s.held - shares, minShares := min s.minShares (s.held - shares),
    requested := left, unlockSlot := if gone then 0 else s.unlockSlot,
    limit := if s.delay = 0 then s.limit else if gone then 0 else s.limit - most s shares }

def withdraw (s : State) (slot shares least : Nat) : Option Exit :=
  if fits s slot ∧ 0 < shares ∧ shares ≤ s.held ∧ s.held ≤ s.total ∧
      (s.cooldown = 0 ∨ s.lastDeposit + s.cooldown ≤ slot) ∧
      (s.delay = 0 ∨ (shares ≤ s.requested ∧ s.unlockSlot ≤ slot)) ∧
      0 < least ∧ least ≤ price s shares then
    some ⟨price s shares, afterExit s shares⟩
  else none

/-- The authenticated market lookup in forfeitRead supplies marketPresent.
    A missing market counts as zero backing. This burns the entire receipt. -/
def worth (s : State) (marketPresent : Bool) : Nat :=
  s.held * (if marketPresent then money s else 0) / s.total

def forfeit (s : State) (marketPresent : Bool) : Option State :=
  if fits s 0 ∧ 0 < s.held ∧ s.held ≤ s.total ∧ worth s marketPresent = 0 then
    some { s with
      total := s.total - s.held, held := 0, minShares := 0,
      requested := 0, unlockSlot := 0, limit := 0 }
  else none

theorem part_le_cash {s : State} {shares : Nat} (pos : 0 < shares) (bound : shares ≤ s.total) :
    part s shares ≤ s.cash := by
  have h := Nat.mul_le_mul_right s.cash bound
  rw [Nat.mul_comm s.total s.cash] at h
  unfold part
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (Nat.lt_of_lt_of_le pos bound)).2
  rw [Nat.succ_mul]
  omega

theorem payout_bounds {s : State} {slot shares least : Nat} {e : Exit}
    (ok : withdraw s slot shares least = some e) :
    0 < least ∧ least ≤ e.payout ∧ e.payout ≤ s.cash ∧ e.payout ≤ most s shares := by
  unfold withdraw at ok
  split at ok
  · rename_i accepted
    rcases accepted with ⟨_, pos, held, total, _, _, hp, hl⟩
    cases ok
    exact ⟨hp, hl, Nat.le_trans (Nat.min_le_left _ _)
      (part_le_cash pos (Nat.le_trans held total)), Nat.min_le_right _ _⟩
  · contradiction

theorem withdraw_conserves {s : State} {slot shares least : Nat} {e : Exit}
    (ok : withdraw s slot shares least = some e) :
    e.next.cash + e.payout = s.cash ∧ e.next.total + shares = s.total ∧
    e.next.held + shares = s.held := by
  have h := (payout_bounds ok).2.2.1
  unfold withdraw at ok
  split at ok
  · rename_i accepted
    rcases accepted with ⟨_, _, held, total, _⟩
    cases ok
    exact ⟨Nat.sub_add_cancel h, Nat.sub_add_cancel (Nat.le_trans held total),
      Nat.sub_add_cancel held⟩
  · contradiction

theorem forfeit_zero {s next : State} {present : Bool} (ok : forfeit s present = some next) :
    worth s present = 0 ∧ next.cash = s.cash ∧ next.held = 0 ∧ next.total + s.held = s.total := by
  unfold forfeit at ok
  split at ok
  · rename_i accepted
    rcases accepted with ⟨_, _, bound, zero⟩
    cases ok
    exact ⟨zero, rfl, rfl, Nat.sub_add_cancel bound⟩
  · contradiction

end DecisionGov.Receipt
