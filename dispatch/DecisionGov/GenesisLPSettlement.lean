import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslPubkeyQuery

/-!
Optional caller side of creditNet. Import this from the accounting program.
There is no public instruction that accepts an untrusted amount and signs
for it. The accounting handler supplies the settled output of its own
calculation, covers all liabilities and retires the corresponding revenue
in the same transaction. All slots below belong to that handler.
-/
set_option autoImplicit false

namespace DecisionGov.GenesisLPSettlement
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

abbrev custodyId : Pubkey :=
  ⟨0x4c4c4c4c4c4c4c4c, 0x4c4c4c4c4c4c4c4c, 0x4c4c4c4c4c4c4c4c, 0x4c4c4c4c4c4c4c4c⟩

structure Accounts (ι : Type) where
  book : ι
  cfg : ι
  accounting : ι
  authority : ι
  source : ι
  mint : ι
  lp : ι
  dest : ι
  token : ι
  custody : ι
  market : ι

variable {ι : Type}

/-- Use the calling program ID and the market authenticated against
    cfg[352]. The recipient derives the same seeds directly from cfg. -/
@[inline, dsl_unroll] def signerFor (a : Accounts ι) : PdaCheck ι where
  tag := 0x3174656e
  seed1 := .account a.cfg
  seed2 := .account a.market
  account := a.authority

@[inline, dsl_unroll] def payment (a : Accounts ι) : BoundCpiSpecExt ι UInt64 Unit :=
  -- The caller pins the owner of the book to custodyId. Bind the CPI
  -- to that exact owner, as well as the explicit program account.
  .unsigned (.key (.owner a.book)) a.custody 688 16
    (fun amount _ _ => .u8 2 <| .u64 amount .nil)
    (fun _ _ _ => .cons a.book true false <| .cons a.cfg false false <|
      .cons a.accounting false false <| .cons a.authority false true <|
      .cons a.source true false <| .cons a.mint false false <| .cons a.lp false false <|
      .cons a.dest true false <| .cons a.token false false .nil)

/-- Call only after authenticating the specific book, config, source
    and beneficiary against the accounting program's market records. -/
@[inline, dsl_unroll] def deliver (a : Accounts ι) (net : UInt64)
    (p : Query.Cursor ι) : SolanaM Unit := do
  DslCpiEffect.requirePubkeyEq (p.slot a.custody) custodyId
  runWithSigner (signerFor a).gate (fun signer cursor =>
    (payment a).toAfterSigned signer net 0 () cursor) p

end DecisionGov.GenesisLPSettlement
