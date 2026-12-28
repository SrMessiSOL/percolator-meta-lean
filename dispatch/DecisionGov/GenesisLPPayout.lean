import DecisionGov.GenesisLPCommon

/-!
The DAO can spend settled surplus after both seed deposits. A payment order
fixes the recipient token account, its authority and the number of quote atoms
before voting. Hermit's GVRP carries (actionKind 0, targetKind 255, order,
LP authority, amount). This local convention is disjoint from Incentives'
AddTarget kinds 0 to 2. A successful payment consumes the order permanently.
-/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

namespace DecisionGov.GenesisLP
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

namespace Payout

private abbrev bad := Err.invalidAccountData
private abbrev pending : UInt64 := 0x31524f51 -- QOR1
private abbrev paid : UInt64 := 0x32524f51 -- QOR2

@[inline, dsl_unroll] def realmRecord {ι : Type} : AccountSpec ι :=
  { minSize := 160, exactSize := some 160, tag := some (0, 0x4c525446) }

@[inline, dsl_unroll] def liveRealm {ι : Type} {l : Nat} (book realm : ι) : Query ι l Unit := do
  requireKeyEqConst (.owner realm) govId
  requireLamports realm
  Query.check ((← word book 200) == 2) bad
  Query.check (← same (.field book 40) (.account realm)) bad
  Query.check (← same (.field book 168) (.field realm 40)) bad

structure Request where
  ledger : Pubkey
  recipient : Pubkey
  authority : Pubkey
  amount : UInt64
  firstId : UInt64

accounts Prepare := book, realm, order, dest

open Prepare in
/-- Op 6. The signer supplies a fresh 120-byte order account owned by this
    program. Creating an order alone gives no right to transfer funds. -/
@[inline] def prepare (_ : UInt64) : Handler 1 (Fin Prepare.count) 9 Request Unit where
  targets := fun _ => order
  specs := [(book, bookSpec false), (realm, realmRecord),
    (order, { owner := .program, writable := true, signer := true, minSize := 120,
              exactSize := some 120, magic := some (0, 0) }),
    (dest, { minSize := 165, exactSize := some 165 })]
  read := do
    Query.check ((← ixLen) == 9 && (← argByteAt 0) == 6) Err.invalidInstructionData
    liveRealm book realm
    requireKeyEqConst (.owner dest) tokenId
    requireLamports dest
    Query.check ((← byte dest 108) == 1) bad
    Query.check (← same (.field dest 0) (.field book 168)) bad
    let firstId ← word realm 152
    Query.check ((← word book 240) <= firstId) bad
    return ⟨← readKey book, ← readKey dest, ← pubkeyField dest 32, ← arg 1, firstId⟩
  compute := fun r _ => Scalar.require (r.amount > 0) bad
  fields := fun _ r _ _ =>
    Writes.put 0 pending <| putPubkey 8 r.ledger <| putPubkey 40 r.recipient <|
    putPubkey 72 r.authority <| Writes.put 104 r.amount <| Writes.put 112 r.firstId Writes.nil
  event := fun r slot _ => ⟨6, r.firstId, r.amount, slot, 0⟩

structure Payment where
  proposalId : UInt64
  amount : UInt64
  available : UInt64
  decimals : UInt8

accounts Pay := book, realm, order, proposal, lp, mint, source, dest, token

open Pay in
/-- Classic SPL TransferChecked, signed only by the LP derived from the book. -/
@[inline] def transfer : BoundCpiSpecExt (Fin Pay.count) Payment UInt64 :=
  .unsigned (.const tokenId) token 328 16
    (fun v _ _ => .u8 12 <| .u64 v.amount <| .u8 v.decimals .nil)
    (fun _ _ _ => .cons source true false <| .cons mint false false <|
      .cons dest true false <| .cons lp false true .nil)

open Pay in
/-- Op 7. The amount comes from the immutable order. Check both the
    governance allowance and the spendable balance before releasing quote.
    The counter and consumed flag roll back together if the CPI fails. -/
@[inline] def execute (signer : PdaSigner (Fin Pay.count)) (_ : UInt64) :
    Handler 2 (Fin Pay.count) 1 Payment UInt64 where
  targets := fun i => if i = 0 then book else order
  distinct := [(book, order), (source, dest)]
  errAlias := bad
  specs := [(book, bookSpec true), (realm, realmRecord),
    (order, { owner := .program, writable := true, minSize := 120, exactSize := some 120,
              magic := some (0, pending) }),
    (proposal, { minSize := 144, exactSize := some 144, tag := some (0, 0x50525647) }),
    (mint, { owner := .account token, minSize := 82, exactSize := some 82 }),
    (source, tokenSpec token), (dest, tokenSpec token)]
  read := do
    Query.check ((← ixLen) == 1 && (← argByteAt 0) == 7) Err.invalidInstructionData
    liveRealm book realm
    Query.check (← same (.field order 8) (.account book)) bad
    Query.check (← same (.field order 40) (.account dest)) bad
    Query.check (← same (.field order 72) (.field dest 32)) bad
    requireKeyEqConst (.owner proposal) govId
    requireLamports proposal
    Query.check (← same (.field proposal 8) (.account realm)) bad
    Query.check ((← byte proposal 4) == 1 && (← byte proposal 5) == 0 &&
                 (← byte proposal 6) == 255) bad
    Query.check (← same (.field proposal 48) (.account order)) bad
    Query.check (← same (.field proposal 80) (.account lp)) bad
    let number ← word proposal 40
    Query.check ((← word book 240) <= number && (← word order 112) <= number &&
                 number < (← word realm 152)) bad
    let amount ← word order 104
    Query.check (amount > 0 && (← word proposal 112) == amount) bad
    requireTreasury source mint lp token
    Query.check (← same (.field book 168) (.account mint)) bad
    Query.check (← same (.field dest 0) (.account mint)) bad
    Query.check ((← byte mint 45) == 1 && (← byte dest 108) == 1) bad
    Query.check (amount <= (← word source 64)) bad
    return ⟨number, amount, ← word book 232, ← byte mint 44⟩
  compute := fun v _ => Scalar.sub v.available v.amount
  fields := fun i _ _ remaining =>
    if i = 0 then Writes.put 232 remaining Writes.nil else Writes.put 0 paid Writes.nil
  after := fun v slot remaining p => do
    requireAta (p.slot lp) (p.slot token) (p.slot mint) (p.slot source)
    transfer.toAfterSigned signer v slot remaining p
  event := fun v _ remaining => ⟨7, v.proposalId, v.amount, remaining, 0⟩

end Payout

def createOrder (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Payout.Prepare.count
    (fun i => Handler.entry Payout.prepare getClockSlot Err.invalidAccountData i)
    Err.invalidArgument input)

def executeOrder (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Payout.Pay.count
    (fun i => Handler.entryPda (lpCheck Payout.Pay.book Payout.Pay.lp) Payout.execute
      Err.invalidAccountData (input := i)) Err.invalidArgument input)

end DecisionGov.GenesisLP
