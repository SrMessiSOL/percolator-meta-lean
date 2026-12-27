import LeanSVM.Input

/-! Account identity and PDA checks shared by the program entry points. -/
set_option autoImplicit false
namespace DecisionGov.Adapter
open LeanSVM LeanSVM.AccountView

@[inline] def check (ok : Bool) : SolanaM Unit :=
  SolanaM.require ok Err.invalidAccountData

@[inline] def same (a b : Ptr) : SolanaM Unit := do
  check (← pubkeyEq a b)

/-- Each seed is a pointer and a little-endian length. -/
@[inline] def seed (work off ptr len : UInt64) : SolanaM Unit := do
  storeU64 work off ptr
  storeU64 work (off + 8) len

/-- work[0:80] contains up to five seeds. Addresses and bumps go in [80:113]. -/
-- Keep the seed count and stack offsets visible to LeanSVM at each call site.
@[inline] def requirePda (work n owner expected : Ptr) : SolanaM Unit := do
  check ((← tryFindProgramAddress work n owner (work + 80) (work + 112)) == 0)
  same (work + 80) expected

end DecisionGov.Adapter
