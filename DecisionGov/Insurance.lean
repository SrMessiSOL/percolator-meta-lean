import Init

/-!
Current-layout, asset-0 Genesis insurance accounting. Reference:
aeyakovenko/percolator-meta@d1a147cc36d3302fc2115d77a8adae7b4fa87241,
subledger/src/lib.rs:957–1269, 2115–2143, 2256–2272, 2513–2644, 2767–2793.

Amounts are integer base units. The caller binds owners, clocks, voting locks,
custody, the observed balance and terminal market finality to authenticated
state. This pure model does not move assets, simulate long/short domain CPIs
or implement historical layouts. It covers full terminal returns. Accepted
balances fit u64 and share counts fit u128. Intermediate products are exact.
-/
set_option autoImplicit false

namespace DecisionGov.Insurance

inductive Policy where
  | principal | withSurplus
  deriving Repr, BEq, DecidableEq

structure Position where
  owner : Nat
  principal : Nat := 0
  shares : Nat := 0
  generation : Nat := 0
  scale : Nat := 0
  deriving Repr, BEq

structure Pool where
  policy : Policy
  insurance : Nat := 0
  outstanding : Nat := 0
  totalShares : Nat := 0
  generation : Nat := 0
  scale : Nat := 0
  positions : List Position := []
  deriving Repr, BEq

structure Exit where
  pool : Pool
  nominal : Nat
  paid : Nat
  sharesRetired : Nat
  sharesBurned : Nat
  deriving Repr, BEq

def start (policy : Policy) : Pool := { policy }

def position (p : Pool) (owner : Nat) : Option Position :=
  p.positions.find? fun x => x.owner == owner

def principalOf (p : Pool) (owner : Nat) : Nat :=
  ((position p owner).map Position.principal).getD 0

/-- A fresh observation changes no principal, shares or votes. -/
def observe (p : Pool) (insurance : Nat) : Option Pool :=
  if insurance < 2^64 then some { p with insurance } else none

def priced (policy : Policy) (insurance principal : Nat) : Nat :=
  match policy with
  | .principal => min insurance principal
  | .withSurplus => insurance

def balance (p : Pool) := priced p.policy p.insurance p.outstanding

def ceilDiv (n d : Nat) := (n + d - 1) / d

def virtualShares (scale : Nat) :=
  if scale ≥ 20 then 1 else ceilDiv 1000000 (2^scale)

def redeem (shares funds supply offset : Nat) :=
  shares * (funds + 1) / (supply + offset)

private def validPool (p : Pool) : Prop :=
  p.insurance < 2^64 ∧ p.outstanding < 2^64 ∧ p.totalShares < 2^128 ∧
  p.generation < 2^20 ∧ p.scale < 2^20

private instance (p : Pool) : Decidable (validPool p) := by
  unfold validPool
  infer_instance

private def compatible (p : Pool) (x : Position) : Prop :=
  x.shares < 2^128 ∧ x.scale < 2^20 ∧ x.principal ≤ p.outstanding ∧
  (x.generation < p.generation ∨ (x.generation = p.generation ∧ x.scale ≤ p.scale))

private instance (p : Pool) (x : Position) : Decidable (compatible p x) := by
  unfold compatible
  infer_instance

/-- Lazy normalization. Earlier loss generations are extinct even if
    the market has since been fully recapitalized. -/
def currentShares (p : Pool) (x : Position) : Nat :=
  if x.generation ≠ p.generation ∨ p.scale - x.scale ≥ 128 then 0
  else x.shares / 2^(p.scale - x.scale)

private def replace (p : Pool) (x : Position) : List Position :=
  x :: p.positions.filter (fun prev => prev.owner != x.owner)

private def resetIfEmpty (p : Pool) : Pool :=
  if balance p = 0 ∧ 0 < p.totalShares then
    if p.outstanding = 0 then { p with totalShares := 0 }
    else { p with totalShares := 0, generation := p.generation + 1, scale := 0 }
  else p

structure Issue where
  supply : Nat
  scale : Nat
  minted : Nat
  deriving Repr, BEq

/-- Repeatedly halve the pool's pricing supply, rounding up. The first mint
    after rescaling also rounds up. Existing positions round down lazily. -/
private def fit (amount denom limit : Nat) : Nat → Nat → Nat → Bool → Option Issue
  | 0, _, _, _ => none
  | fuel + 1, supply, scale, rescaled =>
    let basis := supply + virtualShares scale
    let minted := if rescaled then ceilDiv (amount * basis) denom else amount * basis / denom
    if basis ≤ limit ∧ basis + minted < 2^128 then some ⟨supply, scale, minted⟩
    else if 1 < supply ∧ scale + 1 < 2^20 then
      fit amount denom limit fuel (ceilDiv supply 2) (scale + 1) true
    else none

def issue (p : Pool) (amount : Nat) : Option Issue :=
  let denom := balance p + 1
  let limit := (2^128 - 1) * denom / (denom + amount)
  fit amount denom limit 129 p.totalShares p.scale false

def immediateValue (p : Pool) (amount : Nat) (i : Issue) : Nat :=
  redeem i.minted (balance p + amount) (i.supply + i.minted) (virtualShares i.scale)

private def enter (p : Pool) (x : Position) (amount : Nat) (i : Issue) : Option Pool :=
  let q := { p with totalShares := i.supply, scale := i.scale }
  let owned := currentShares q x
  let value := immediateValue p amount i
  if compatible q x ∧ owned ≤ i.supply ∧ 0 < i.minted ∧
      0 < value ∧ amount ≤ value + 1 ∧ i.supply + i.minted < 2^128 then
    let next : Position :=
      ⟨x.owner, x.principal + amount, owned + i.minted, q.generation, q.scale⟩
    some { q with insurance := p.insurance + amount, outstanding := p.outstanding + amount,
                  totalShares := i.supply + i.minted, positions := replace p next }
  else none

/-- A top-up keeps the owner's old nominal amount, but mints at today's
    price. A fully retired position is a tombstone and cannot reenter. -/
def deposit (p : Pool) (owner amount : Nat) : Option Pool :=
  let q := resetIfEmpty p
  let prev := position p owner
  let x := prev.getD { owner, generation := q.generation, scale := q.scale }
  if validPool p ∧ q.generation < 2^20 ∧ 0 < owner ∧ owner < 2^256 ∧
      0 < amount ∧ p.insurance + amount < 2^64 ∧ p.outstanding + amount < 2^64 ∧
      (prev = none ∨ 0 < x.principal) then
    match issue q amount with
    | some i => enter q x amount i
    | none => none
  else none

/-- With principal protection as a ceiling, losses are still realized.
    The surplus policy values the same shares against the full balance. -/
def payout (p : Pool) (nominal shares : Nat) : Nat :=
  let value := redeem shares (balance p) p.totalShares (virtualShares p.scale)
  match p.policy with
  | .principal => min nominal value
  | .withSurplus => value

/-- Leave unowned rounding reserve so that the next holder cannot collect
    the first holder's rounding dust. -/
def safeBurn (retired before after supply offset : Nat) : Nat :=
  let basis := supply + offset
  min retired (basis - ceilDiv ((after + 1) * basis) (before + 1))

private def settle (p : Pool) (x : Position) : Exit :=
  let shares := currentShares p x
  let paid := payout p x.principal shares
  let funds := p.insurance - paid
  let outstanding := p.outstanding - x.principal
  let after := priced p.policy funds outstanding
  let burned := safeBurn shares (balance p) after p.totalShares (virtualShares p.scale)
  let supply := if outstanding = 0 then
      match p.policy with
      | .principal => 0
      | .withSurplus => after * 1000000
    else p.totalShares - burned
  let tomb : Position := { owner := x.owner, generation := p.generation, scale := p.scale }
  let next := { p with insurance := funds, outstanding, totalShares := supply,
                       scale := if outstanding = 0 then 0 else p.scale,
                       positions := replace p tomb }
  ⟨next, x.principal, paid, shares, burned⟩

/-- Full public terminal retirement. The election must independently authorize
    closure at this slot and remove the owner's exact live ballot atomically. -/
def retire (p : Pool) (owner : Nat) (resolvedEmpty : Bool) : Option Exit :=
  match position p owner with
  | none => none
  | some x =>
    if resolvedEmpty = true ∧ validPool p ∧ compatible p x ∧ 0 < x.principal ∧
        currentShares p x ≤ p.totalShares ∧ p.totalShares + virtualShares p.scale < 2^128 then
      some (settle p x)
    else none

/-! ## Share pricing and safety -/

theorem virtual_positive (scale : Nat) : 0 < virtualShares scale := by
  unfold virtualShares
  split
  · exact Nat.zero_lt_one
  · apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos scale)).2
    omega

/-- The plus-one price offset cannot overdraw the live balance. This follows
    from the formula itself, with no cap on the surplus-policy redemption. -/
theorem redeem_bound {shares supply offset : Nat} (funds : Nat)
    (owned : shares ≤ supply) (pos : 0 < offset) :
    redeem shares funds supply offset ≤ funds := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < supply + offset)).2
  rw [Nat.mul_comm shares]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos funds)

theorem payout_bound (p : Pool) (n q : Nat) (owned : q ≤ p.totalShares) :
    payout p n q ≤ p.insurance := by
  have h := redeem_bound (balance p) owned (virtual_positive p.scale)
  have f : balance p ≤ p.insurance := by
    unfold balance priced
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  unfold payout
  split
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans h f)
  · exact Nat.le_trans h f

theorem principal_cap (p : Pool) (n q : Nat) (policy : p.policy = .principal) :
    payout p n q ≤ n := by
  simp only [payout, policy]
  exact Nat.min_le_left _ _

theorem extinct_position (p : Pool) (x : Position) (old : x.generation < p.generation) :
    currentShares p x = 0 ∧ payout p x.principal (currentShares p x) = 0 := by
  have zero : currentShares p x = 0 := by simp [currentShares, Nat.ne_of_lt old]
  refine ⟨zero, ?_⟩
  rw [zero]
  unfold payout
  split <;> simp [redeem]

private theorem ceil_upper (n d : Nat) (positive : 0 < d) : n ≤ ceilDiv n d * d := by
  have rem := Nat.mod_lt (n + d - 1) positive
  have eq := Nat.div_add_mod (n + d - 1) d
  rw [Nat.mul_comm d] at eq
  unfold ceilDiv
  omega

/-- Non-appreciation expressed by cross multiplication. With a positive
    virtual offset both sides represent valid exchange rates. -/
theorem burn_rate_safe (retired before after supply offset : Nat) (lower : after ≤ before) :
    (after + 1) * (supply + offset) ≤
      (before + 1) * (supply + offset - safeBurn retired before after supply offset) := by
  let basis := supply + offset
  let required := ceilDiv ((after + 1) * basis) (before + 1)
  have cap : required ≤ basis := by
    apply (Nat.div_le_iff_le_mul (Nat.succ_pos before)).2
    have h : (after + 1) * basis ≤ (before + 1) * basis :=
      Nat.mul_le_mul_right basis (Nat.succ_le_succ lower)
    rw [Nat.mul_comm (before + 1)] at h
    simp only [Nat.succ_eq_add_one]
    omega
  have floor : required ≤ basis - min retired (basis - required) := by omega
  have top := ceil_upper ((after + 1) * basis) (before + 1) (Nat.succ_pos before)
  rw [Nat.mul_comm _ (before + 1)] at top
  exact Nat.le_trans top (Nat.mul_le_mul_left _ floor)

theorem deposit_conserved {p q : Pool} {owner amount : Nat}
    (h : deposit p owner amount = some q) :
    q.insurance = p.insurance + amount ∧ q.outstanding = p.outstanding + amount ∧
      q.policy = p.policy := by
  have reset : (resetIfEmpty p).insurance = p.insurance ∧
      (resetIfEmpty p).outstanding = p.outstanding ∧ (resetIfEmpty p).policy = p.policy := by
    unfold resetIfEmpty
    split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  unfold deposit at h
  dsimp only at h
  split at h
  · split at h
    · unfold enter at h
      dsimp only at h
      split at h
      · cases h
        exact ⟨congrArg (· + amount) reset.1, congrArg (· + amount) reset.2.1, reset.2.2⟩
      · contradiction
    · contradiction
  · contradiction

theorem deposit_rounding {p q : Pool} {owner amount : Nat}
    (h : deposit p owner amount = some q) :
    ∃ i, issue (resetIfEmpty p) amount = some i ∧ 0 < i.minted ∧
      0 < immediateValue (resetIfEmpty p) amount i ∧
      amount ≤ immediateValue (resetIfEmpty p) amount i + 1 := by
  unfold deposit at h
  dsimp only at h
  split at h
  · split at h
    · rename_i i hi
      unfold enter at h
      dsimp only at h
      split at h
      · rename_i ok
        obtain ⟨_, _, m, v, bound, _⟩ := ok
        exact ⟨i, hi, m, v, bound⟩
      · contradiction
    · contradiction
  · contradiction

private theorem exit_details {p : Pool} {owner : Nat} {resolved : Bool} {e : Exit}
    (h : retire p owner resolved = some e) :
    ∃ x, position p owner = some x ∧ resolved = true ∧
      0 < x.principal ∧ x.principal ≤ p.outstanding ∧
      currentShares p x ≤ p.totalShares ∧ e = settle p x := by
  unfold retire at h
  split at h
  · contradiction
  · rename_i x hx
    split at h
    · rename_i ok
      cases h
      exact ⟨x, hx, ok.1, ok.2.2.2.1, ok.2.2.1.2.2.1, ok.2.2.2.2.1, rfl⟩
    · contradiction

theorem retire_bounds {p : Pool} {owner : Nat} {resolved : Bool} {e : Exit}
    (h : retire p owner resolved = some e) :
    resolved = true ∧ e.nominal = principalOf p owner ∧ 0 < e.nominal ∧
    e.paid ≤ p.insurance ∧ (p.policy = .principal → e.paid ≤ e.nominal) ∧
    e.sharesBurned ≤ e.sharesRetired ∧ e.sharesRetired ≤ p.totalShares := by
  obtain ⟨x, hx, final, hn, _, owned, rfl⟩ := exit_details h
  exact ⟨final, by simp [principalOf, hx, settle], hn,
    payout_bound p x.principal _ owned, principal_cap p x.principal (currentShares p x),
    Nat.min_le_left _ _, owned⟩

/-- The entire nominal claim disappears even when the loss-adjusted payout
    is zero, and only actual payment reduces the insurance balance. -/
theorem retire_conserved {p : Pool} {owner : Nat} {resolved : Bool} {e : Exit}
    (h : retire p owner resolved = some e) :
    e.pool.insurance + e.paid = p.insurance ∧
    e.pool.outstanding + e.nominal = p.outstanding ∧ e.pool.policy = p.policy := by
  obtain ⟨x, _, _, _, nominal, owned, rfl⟩ := exit_details h
  exact ⟨Nat.sub_add_cancel (payout_bound p x.principal _ owned),
    Nat.sub_add_cancel nominal, rfl⟩

theorem no_second_retirement {p : Pool} {owner : Nat} {resolved : Bool} {e : Exit}
    (h : retire p owner resolved = some e) (later : Bool) :
    retire e.pool owner later = none := by
  obtain ⟨x, hx, _, _, _, _, rfl⟩ := exit_details h
  have found := List.find?_some (l := p.positions) (p := fun y : Position => y.owner == owner) hx
  have id : x.owner = owner := beq_iff_eq.mp found
  simp [retire, position, settle, replace, id]

end DecisionGov.Insurance
