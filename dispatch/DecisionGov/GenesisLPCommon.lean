import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslBranch
import DecisionGov.AccountKeys

/-! Shared checks for the new DAO profile. The policy account holds the
    amounts and immutable identities. A distinct, system-owned PDA signs
    for its two ATAs and pays the rent for the Hermit market. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

namespace DecisionGov.GenesisLP
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

/-- Program identities for the local profile, bound at compilation. -/
abbrev govId : Pubkey :=
  ⟨0x4747474747474747, 0x4747474747474747, 0x4747474747474747, 0x4747474747474747⟩
abbrev escrowId : Pubkey :=
  ⟨0x4545454545454545, 0x4545454545454545, 0x4545454545454545, 0x4545454545454545⟩
abbrev tokenId : Pubkey :=
  ⟨CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3⟩

/-- GLP1 with the serial LP reserve, Genesis support threshold and live campaign. -/
abbrev bookSize : UInt64 := 336

@[inline, dsl_unroll] def bookSpec {ι : Type} (w : Bool) : AccountSpec ι :=
  { owner := .program, writable := w, minSize := bookSize, exactSize := some bookSize,
    magic := some (0, 0x31504c47) }

@[inline, dsl_unroll] def lpCheck {ι : Type} (book lp : ι) : PdaCheck ι where
  tag := 0x31706c67 -- glp1
  seed1 := .account book
  account := lp

@[inline, dsl_unroll] def tokenSpec {ι : Type} (tok : ι) : AccountSpec ι :=
  { owner := .account tok, writable := true, minSize := 165, exactSize := some 165 }

/-- An ordinary initialized SPL token account, with neither a delegate
    nor a third party able to close it. Only classic SPL is supported. -/
@[inline, dsl_unroll] def requireTreasury {ι : Type} {l : Nat}
    (wallet mint lp tok : ι) : Query ι l Unit := do
  requireKeyEqConst (.account tok) tokenId
  Query.check (← same (.field wallet 0) (.account mint)) Err.invalidAccountData
  Query.check (← same (.field wallet 32) (.account lp)) Err.invalidAccountData
  Query.check ((← byte wallet 108) == 1 && (← tag wallet 72) == 0 &&
    (← tag wallet 109) == 0 && (← tag wallet 129) == 0) Err.invalidAccountData

/- The associated token program has three key seeds with no four-byte tag.
    All custody operations use the same canonical account per mint. -/
open LeanSVM.AccountView DecisionGov.Adapter in
@[noinline] def requireAta (lp tok mint dest : AccountView) : SolanaM Unit := do
  let w ← stackAlloc 152
  storeU64 w 120 0xf189244e8f25978c
  storeU64 w 128 0x830d8e1429103dbb
  storeU64 w 136 0x8410ffda99135a0b
  storeU64 w 144 0x59f8e9dbd87b8e04
  seed w 0 (keyPtr lp) 32
  seed w 16 (keyPtr tok) 32
  seed w 32 (keyPtr mint) 32
  requirePda w 3 (w+120) (keyPtr dest)

end DecisionGov.GenesisLP
