import LeanSVM.Math
import DecisionGov.Adapter

/-! Exact share pricing for the current v16 insurance pool. All amounts are
    atoms. Share counters have two little-endian limbs and intermediate products
    have three. The caller validates the account layouts and nominal principal. -/
set_option autoImplicit false
namespace DecisionGov.InsuranceShares
open LeanSVM LeanSVM.AccountView
open Adapter (check)

private structure Shares where
  lo : UInt64
  hi : UInt64

@[inline] private def readShares (p : Ptr) : SolanaM Shares := do
  return ⟨← loadU64 p 0, ← loadU64 p 8⟩

@[inline] private def writeShares (p : Ptr) (x : Shares) : SolanaM Unit := do
  storeU64 p 0 x.lo
  storeU64 p 8 x.hi

@[inline] private def generation (p : Ptr) : SolanaM UInt64 := do
  return (← loadU32 p 0).toUInt64 ||| ((← loadU8 p 4).toUInt64 <<< 32)

@[inline] private def setGeneration (p : Ptr) (g : UInt64) : SolanaM Unit := do
  storeU32 p 0 g.toUInt32
  storeU8 p 4 (g >>> 32).toUInt8

@[inline] private def le (x y : Shares) : Bool :=
  x.hi < y.hi || (x.hi == y.hi && x.lo <= y.lo)

@[inline] private def plus (x y : Shares) : Shares :=
  let lo := x.lo + y.lo
  ⟨lo, x.hi + y.hi + (if lo < x.lo then 1 else 0)⟩

@[inline] private def minus (x y : Shares) : Shares :=
  ⟨x.lo - y.lo, x.hi - y.hi - (if x.lo < y.lo then 1 else 0)⟩

@[inline] private def shr (x : Shares) (n : UInt64) : Shares :=
  if n == 0 then x
  else if n >= 128 then ⟨0, 0⟩
  else if n >= 64 then ⟨x.hi >>> (n - 64), 0⟩
  else ⟨(x.lo >>> n) ||| (x.hi <<< (64 - n)), x.hi >>> n⟩

@[noinline] private def upper (x y : UInt64) : UInt64 :=
  let a := x >>> 32
  let b := x &&& 0xffffffff
  let c := y >>> 32
  let d := y &&& 0xffffffff
  let cross := ((b*d) >>> 32) + ((a*d) &&& 0xffffffff) + ((b*c) &&& 0xffffffff)
  a*c + ((a*d) >>> 32) + ((b*c) >>> 32) + (cross >>> 32)

@[inline] private def product (x : Shares) (y : UInt64) : UInt64 × UInt64 × UInt64 :=
  let carry := upper x.lo y
  let mid := x.hi * y + carry
  (upper x.hi y + (if mid < carry then 1 else 0), mid, x.lo * y)

/-- Each caller supplies a nonzero divisor greater than the high word. -/
@[noinline] private def quotient (hi lo divisor : UInt64) : UInt64 :=
  if hi == 0 then lo / divisor else Math.div128 hi lo divisor

/-- 128 × 64 ÷ 64, with a checked two-word result. The first division
    leaves a one-word remainder. Its low limb suffices to reconstruct it. -/
@[inline] private def scaled (x : Shares) (mult divisor : UInt64) (ceil : Bool) :
    SolanaM Shares := do
  let (hi, mid, lo) := product x mult
  check (hi < divisor)
  let qh := quotient hi mid divisor
  let ql := quotient (mid - qh * divisor) lo divisor
  let q : Shares := ⟨ql, qh⟩
  if ceil && ql * divisor != lo then
    let next := plus q ⟨1, 0⟩
    check (le q next)
    return next
  return q

@[inline] private def productFits (x : Shares) (factor h m l : UInt64) : Bool :=
  let (a, b, c) := product x factor
  a < h || (a == h && (b < m || (b == m && c <= l)))

private theorem decrease (n : UInt64) (h : n ≠ 0) : (n - 1).toNat < n.toNat := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hn : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- The quotient for a redemption cannot exceed live collateral, at most
    10^16 atoms in this engine. Determine its 54 bits from high to low. -/
private def priceLoop (dLo dHi h m l guess fuel : UInt64) : UInt64 :=
  if hz : fuel = 0 then guess
  else
    let candidate := guess ||| ((1 : UInt64) <<< (fuel - 1))
    let next := if productFits ⟨dLo,dHi⟩ candidate h m l then candidate else guess
    priceLoop dLo dHi h m l next (fuel - 1)
termination_by fuel.toNat
decreasing_by exact decrease fuel hz

@[inline] private def price (x basis : Shares) (numerator : UInt64) : UInt64 :=
  let (h,m,l) := product x numerator
  if basis.hi == 0 then quotient m l basis.lo else priceLoop basis.lo basis.hi h m l 0 54

@[inline] private def offset (epoch : UInt64) : UInt64 :=
  if epoch >= 20 then 1 else (999999 >>> epoch) + 1

/-- Bound the basis once using the exact maximum allowed by Rust. Each
    unsuccessful retry halves the pool supply, rounding up. -/
private def scaleLoop (lo hi maxLo maxHi epoch fuel : UInt64) : UInt64 :=
  if hz : fuel = 0 then 0x100000
  else
    let supply : Shares := ⟨lo, hi⟩
    let basis := plus supply ⟨offset epoch, 0⟩
    if le supply basis && le basis ⟨maxLo, maxHi⟩ then epoch
    else
      let half := plus (shr supply 1) ⟨lo &&& 1, 0⟩
      scaleLoop half.lo half.hi maxLo maxHi (epoch + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact decrease fuel hz

@[inline] private def align (x : Shares) (prev current : UInt64) : SolanaM Shares := do
  let oldReset := prev &&& 0xfffff
  let reset := current &&& 0xfffff
  check (oldReset < reset || (oldReset == reset && prev <= current))
  if oldReset < reset then return ⟨0,0⟩
  return shr x ((current >>> 20) - (prev >>> 20))

@[inline] private def priced (policy : UInt8) (live outstanding : UInt64) : UInt64 :=
  if policy == 0 && live > outstanding then outstanding else live

/-- Mint at the pre-deposit exchange rate. A fully impaired pool with
    surviving principal advances its reset generation before accepting funds. -/
@[noinline] def deposit (pool pos : AccountView) (amount live : UInt64) : SolanaM Unit := do
  let outstanding ← readDataU64 pool 80
  let balance := priced (← readDataU8 pool 88) live outstanding
  let total ← readShares (dataPtr pool + 192)
  let prior ← generation (dataPtr pool + 91)
  let wiped := balance == 0 && (total.lo != 0 || total.hi != 0)
  let baseGen := if wiped && outstanding != 0 then (prior &&& 0xfffff) + 1 else prior
  if wiped && outstanding != 0 then check (baseGen <= 0xfffff)
  let base : Shares := if wiped then ⟨0,0⟩ else total
  let initial := baseGen >>> 20
  let cap ← scaled ⟨0xffffffffffffffff, 0xffffffffffffffff⟩ (balance+1) (balance+1+amount) false
  let epoch := scaleLoop base.lo base.hi cap.lo cap.hi initial 129
  check (epoch <= 0xfffff)
  let current : UInt64 := (baseGen &&& (0xfffff : UInt64)) ||| (epoch <<< 20)
  let changed := epoch != initial
  -- Repeated upward halving equals 1 + floor((total-1)/2^steps).
  let supply := if changed then plus (shr (minus base ⟨1,0⟩) (epoch-initial)) ⟨1,0⟩ else base
  let basis := plus supply ⟨offset epoch, 0⟩
  let minted ← scaled basis amount (balance+1) changed
  let post := plus supply minted
  let newBasis := plus post ⟨offset epoch, 0⟩
  check (le supply post && le post newBasis && (minted.lo != 0 || minted.hi != 0))
  -- Immediate redemption must be positive and at most one atom below
  -- the deposit. Cross-multiply to avoid an extra wide division.
  let minimum := if amount > 1 then amount - 1 else 1
  let (hi, mid, lo) := product minted (balance+1+amount)
  check (productFits newBasis minimum hi mid lo)
  let owned ← align (← readShares (dataPtr pos + 104)) (← generation (dataPtr pos + 99)) current
  check (le owned supply)
  writeShares (dataPtr pos + 104) (plus owned minted)
  writeShares (dataPtr pool + 192) post
  setGeneration (dataPtr pos + 99) current
  setGeneration (dataPtr pool + 91) current

/-- Retire nominal shares and return the actual SPL payment. Unowned
    rounding shares keep a later claimant from collecting earlier dust. -/
@[noinline] def redeem (pool pos : AccountView) (amount live : UInt64) : SolanaM UInt64 := do
  let outstanding ← readDataU64 pool 80
  let principal ← readDataU64 pos 72
  let policy ← readDataU8 pool 88
  let balance := priced policy live outstanding
  let supply ← readShares (dataPtr pool + 192)
  let current ← generation (dataPtr pool + 91)
  let owned ← align (← readShares (dataPtr pos + 104)) (← generation (dataPtr pos + 99)) current
  let basis := plus supply ⟨offset (current >>> 20), 0⟩
  check (le owned supply && le supply basis && amount <= principal && principal <= outstanding)
  let retired ← scaled owned amount principal false
  let value := price retired basis (balance + 1)
  let paid := priced policy value amount
  check (paid <= live)
  let remaining := outstanding - amount
  let after := priced policy (live - paid) remaining
  check (after <= balance)
  -- basis - ceil(basis*(after+1)/(balance+1)) = floor(basis*(balance-after)/(balance+1)).
  let limit ← scaled basis (balance - after) (balance+1) false
  let burn := if le retired limit then retired else limit
  writeShares (dataPtr pos + 104) (minus owned retired)
  setGeneration (dataPtr pos + 99) current
  if remaining == 0 then
    let residual := if policy == 0 then 0 else after
    writeShares (dataPtr pool + 192) ⟨residual * 1000000, upper residual 1000000⟩
    setGeneration (dataPtr pool + 91) (current &&& 0xfffff)
  else
    writeShares (dataPtr pool + 192) (minus supply burn)
  return paid

end DecisionGov.InsuranceShares
