import Init

/-!
Pure price comparison and single-bid sizing from percolator-meta d1a147c,
twap-program/src/lib.rs. A pair is (COIN atoms, quote atoms). Nat models
exact arithmetic. The public sizing functions check the source's token and
budget widths. An outer none is an error, some none is a valid no-fill.
The caller selects the marginal rate, screens the reserve and ranks the book.
This model does not execute those steps, transfer tokens or measure SBF cost.
-/
set_option autoImplicit false
namespace DecisionGov.Auction

abbrev Pair := Nat × Nat
private def limb := 2^128
private def token := 2^64

/-- Compare COIN per unit of quote. The bid path has u64 legs. -/
def cmpBid (coinA usdA coinB usdB : Nat) : Ordering :=
  compare (coinA * usdB) (coinB * usdA)

/-- High and low u128 limbs of an exact product of two u128 inputs. -/
def wideProduct (a b : Nat) : Pair := (a * b / limb, a * b % limb)

def cmpRate (an ad bn bd : Nat) : Ordering :=
  let (highA, lowA) := wideProduct an bd
  let (highB, lowB) := wideProduct bn ad
  if highA == highB then compare lowA lowB else compare highA highB

theorem wide_product_exact (a b : Nat) :
    (wideProduct a b).2 + 2^128 * (wideProduct a b).1 = a * b :=
  Nat.mod_add_div (a * b) (2^128)

def mulDivFloor (a b d : Nat) : Option Nat :=
  if a < limb ∧ b < limb ∧ d < limb ∧ d ≠ 0 ∧ a*b < limb then some (a*b/d) else none

theorem mul_div_checked {a b d r : Nat} (ok : mulDivFloor a b d = some r) :
    d ≠ 0 ∧ a*b < 2^128 ∧ a*b/d = r := by
  unfold mulDivFloor at ok
  split at ok
  next h => exact ⟨h.2.2.2.1, h.2.2.2.2, Option.some.inj ok⟩
  next => contradiction

def executableIntegerPair (nominalUsd mc mu bc bu : Nat) : Option (Option Pair) := do
  guard (nominalUsd < limb && [mc, mu, bc, bu].all (· < token))
  if nominalUsd == 0 then return none
  let coin ← mulDivFloor nominalUsd mc mu
  if coin == 0 || coin > bc then return none
  let usd ← mulDivFloor coin mu mc
  if usd == 0 || usd > nominalUsd || cmpBid coin usd bc bu == .gt then return none
  return some (coin, usd)

structure IntervalFraction where
  num : Nat
  den : Nat
  leftParent : Option Pair
  rightParent : Option Pair
  deriving BEq, Repr

private def finite (p : Pair) : Option Pair := if p.2 == 0 then none else some p

/-- Continued-fraction inversion of a closed positive interval. Fold the
convergents as terms arrive, with at most 128 nonterminal terms. -/
def simplestIntervalFraction (ln ld un ud : Nat) : Option IntervalFraction := do
  guard ([ln,ld,un,ud].all (fun n => n > 0 && n < token))
  guard (ln*ud ≤ un*ld)
  let mut lower := (ln, ld)
  let mut upper := (un, ud)
  let mut prev2 : Pair := (0,1)
  let mut prev : Pair := (1,0)
  for _ in [0:129] do
    let q := lower.1 / lower.2
    let r := lower.1 % lower.2
    let crosses := decide (upper.1 ≥ (q + 1) * upper.2)
    let t := if r != 0 && crosses then q + 1 else q
    let p := t * prev.1 + prev2.1
    let d := t * prev.2 + prev2.2
    guard (p < limb && d < limb)
    if r == 0 || crosses then
      guard (p > 0 && d > 0 && prev.1 ≤ p && prev.2 ≤ d)
      let other := (p - prev.1, d - prev.2)
      let left := prev.2 != 0 && prev.1 * d < p * prev.2
      let (l, h) := if left then (prev,other) else (other,prev)
      return ⟨p, d, finite l, finite h⟩
    let s := upper.1 - q * upper.2
    guard (s > 0)
    let nextLower := (upper.2, s)
    upper := (lower.2, r)
    lower := nextLower
    prev2 := prev
    prev := (p,d)
  none

/-- Prefer larger quote, then larger COIN for the same quote. -/
def considerLargerPair (best candidate : Option Pair) : Option Pair :=
  match best, candidate with
  | _, none => best
  | none, _ => candidate
  | some (p,q), some (x,y) => if y > q || (y == q && x > p) then candidate else best

private structure Limits where
  cap : Nat
  mc : Nat
  mu : Nat
  bc : Nat
  bu : Nat

-- cap ≤ bu, so (cap+1)*mc and every token cross-product fit in u128.
private def Limits.coinCap (s : Limits) (usd : Nat) : Nat :=
  ((usd + 1) * s.mc - 1) / s.mu

private def Limits.tryCoin (s : Limits) (coin : Nat) : Option Pair :=
  let usd := coin * s.mu / s.mc
  if coin == 0 || usd == 0 || usd > s.cap || cmpBid coin usd s.bc s.bu == .gt
    then none else some (coin,usd)

private def belowBest (best : Option Pair) (usd : Nat) : Bool :=
  best.any (fun p => usd < p.2)

/-- Reduced endpoints a/b and c/d. For a narrow interval, try the largest
permitted denominator in each of at most eight excess residue classes. -/
private def narrow (s : Limits) (a b d det candidate excessMax : Nat) (seed : Option Pair) :
    Option (Option Pair) := do
  if excessMax == 0 then return seed
  let parent ← if b == 1 then some (1,0) else do
    let f ← simplestIntervalFraction a b a b
    f.rightParent
  guard (b * parent.1 == 1 + a * parent.2)
  let mut best := seed
  for excess in [1:excessMax+1] do
    let capacity := b * candidate
    if capacity < excess then continue
    let limit := min s.cap ((capacity - excess) / a)
    let residue := excess * parent.2 % b
    if residue > limit then continue
    let q := residue + (limit - residue) / b * b
    if q == 0 || belowBest best q || d * excess > det * q then continue
    best := considerLargerPair best (s.tryCoin ((a*q + excess) / b))
  return best

/-- Seed the downward projection with the simplest interior fraction,
its multiples and the final in-range point on each parent ray. -/
private def interiorSeed (s : Limits) (a b c d : Nat) (f : IntervalFraction)
    (seed : Option Pair) : Option (Option Pair) := do
  if f.den > s.cap || f.num > s.bc then return seed
  let lots := min (s.cap / f.den) (s.bc / f.num)
  let mut best := considerLargerPair seed (s.tryCoin (lots * f.num))
  for parent in [f.leftParent, f.rightParent] do
    let some (p,q) := parent | continue
    let mut steps := (s.cap - f.den) / q
    if p*b < a*q then
      steps := min steps ((f.num*b - a*f.den) / (a*q - p*b))
    if p*d > c*q then
      steps := min steps ((c*f.den - f.num*d) / (p*d - c*q))
    let coin := f.num + steps*p
    guard (coin < limb && coin*s.mu < limb)
    best := considerLargerPair best (s.tryCoin coin)
  return best

private def project (s : Limits) (best : Option Pair) : Option Pair := Id.run do
  let mut usd := s.cap
  for _ in [0:128] do
    if usd == 0 || belowBest best usd then break
    let coin := min (s.bc * usd / s.bu) (s.coinCap usd)
    if coin == 0 then break
    if coin * s.mu ≥ s.mc * usd then return some (coin,usd)
    let next := coin * s.mu / s.mc
    if next ≥ usd then break
    usd := next
  return best

/-- Bounded max_executable_integer_pair for validated bid legs. Derive both
GCDs internally instead of passing cached values. The 128-step projection
retains the source fallback and makes no global optimality claim. -/
def maxExecutableIntegerPair (remainingUsd mc mu bc bu : Nat) : Option (Option Pair) := do
  guard (remainingUsd < limb && [mc,mu,bc,bu].all (· < token))
  let s : Limits := ⟨min remainingUsd bu, mc, mu, bc, bu⟩
  if s.cap == 0 || mc == 0 || mu == 0 then return none
  guard (bc > 0)
  let candidate := min bc (s.coinCap s.cap)
  if let some pair := s.tryCoin candidate then return some pair
  let mg := Nat.gcd mc mu
  let bg := Nat.gcd bc bu
  let (a,b) := (mc / mg, mu / mg)
  let (c,d) := (bc / bg, bu / bg)
  let marginal := s.tryCoin (min (s.cap / b) (bc / a) * a)
  let best := considerLargerPair marginal (s.tryCoin (candidate / c * c))
  if best == some (candidate,s.cap) then return best
  guard (a*d ≤ c*b)
  let det := c*b - a*d
  if det == 0 then return best
  let budget := det * s.cap
  if budget < limb && budget / d ≤ 8 then
    narrow s a b d det candidate (budget / d) best
  else
    if (b + d + det - 1) / det > s.cap then return best
    let f ← simplestIntervalFraction a b c d
    let seeded ← interiorSeed s a b c d f best
    return project s seeded

end DecisionGov.Auction
