import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslCreateRecordCore
import LeanSVM.Svm.AccountsMacro
import Percolator.Governance.Impl.Layout
import DecisionGov.Identities
import DecisionGov.Policy

/-! Decision market producer for Percolator's dispatch profile. -/
set_option autoImplicit false
namespace Percolator.GovernanceModule
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslGenericEntry
accounts Decision := vault, ephemeral, market, approval, txn, receipt

open Decision

private abbrev bad := Err.invalidAccountData
private abbrev FID : Pubkey :=
  ⟨0x9cc85aef75e10bd7, 0x98e5ae04e6ee0c4f, 0x912bca4adf225b12, 0x78661236e367c505⟩
private abbrev SID : Pubkey :=
  ⟨0x6823e247cec48106, 0x09af87c85e55b1b8, 0xf5a36cb6fb7efc2e, 0xa8b79cacd468bf2f⟩

/-- All three handlers share the same six accounts. The stored transaction
    is longer for AddTarget because it also carries a kind and a program. -/
@[inline] def decisionSpecs (size : UInt64) : List (Fin count × AccountSpec (Fin count)) :=
  [(vault, { signer := true }), (ephemeral, { signer := true }),
   (market, { minSize := 354, exactSize := some 354, magic := some (0, 0x21358874bbbd5e1a) }),
   (approval, { minSize := 102, magic := some (0, 0x21358874bbbd5e1a) }),
   (txn, { minSize := size, exactSize := some size, magic := some (0, 0xcfa20e5164a2faa8) }),
   (receipt, { writable := true, owner := .program, minSize := GovProposal.size,
               exactSize := some GovProposal.size })]

structure DecisionData where
  op : UInt8
  result : UInt8
  status : UInt8
  number : UInt32
  previous : UInt64
  dao : Pubkey
  target : Pubkey
  value : UInt64
  expiry : UInt64

/-- The one stored instruction must name this program, all six accounts
    in order, and the exact payload. Check the variant tail in the handler. -/
@[inline, dsl_unroll] def readDecision {l : Nat} : Query (Fin count) l DecisionData := do
  Query.check ((← ixLen) == UInt64.ofNat l) Err.invalidInstructionData
  requireKeyEqConst (.owner market) FID
  requireKeyEqConst (.owner approval) SID
  Query.check (← same (.owner txn) (.owner approval)) bad
  Query.check ((← tag approval 58) == 1) bad
  Query.check (← same (.field approval 62) (.field market 117)) bad
  Query.check ((← tag approval 94) == 0) bad
  Query.check ((← tag approval 98) == 0) bad
  Query.check (← same (.field market 186) (.account approval)) bad
  Query.check (← same (.field approval 8) (.field txn 8)) bad
  Query.check ((← word approval 40) == (← word txn 72)) bad
  Query.check ((← byte txn 81) == 0) bad
  Query.check ((← tag txn 83) == 1) bad
  Query.check ((← byte txn 88) == 2) bad
  Query.check ((← byte txn 89) == 1) bad
  Query.check ((← byte txn 90) == 1) bad
  Query.check ((← tag txn 91) == 7) bad
  Query.check (← same (.field txn 95) (.account vault)) bad
  Query.check (← same (.field txn 127) (.account ephemeral)) bad
  Query.check (← same (.field txn 159) (.account receipt)) bad
  Query.check (← same (.field txn 191) .program) bad
  Query.check (← same (.field txn 223) (.account market)) bad
  Query.check (← same (.field txn 255) (.account approval)) bad
  Query.check (← same (.field txn 287) (.account txn)) bad
  Query.check ((← tag txn 319) == 1) bad
  Query.check ((← byte txn 323) == 3) bad
  Query.check ((← tag txn 324) == 6) bad
  Query.check ((← tag txn 328) == 0x05040100) bad
  Query.check ((← byte txn 332) == 6) bad
  Query.check ((← byte txn 333) == 2) bad
  Query.check ((← tag txn 334) == UInt32.ofNat l) bad
  let op ← argByteAt 0
  let target ← argPubkeyAt 1
  let value ← argAt 33
  let expiry ← argAt 41
  Query.check ((← byte txn 338) == op) bad
  requirePubkeyFieldEqConst txn 339 target
  Query.check ((← word txn 371) == value) bad
  Query.check ((← word txn 379) == expiry) bad
  return ⟨op, ← byte market 52, ← byte approval 48, ← tag market 8, ← word receipt 0,
    ← pubkeyField market 117, target, value, expiry⟩

@[inline] def decideAction (d : DecisionData) (slot : UInt64) : Scalar Unit :=
  Scalar.require (DecisionGov.publishable d.result d.status d.op d.number d.previous d.value slot d.expiry) bad

@[inline, dsl_unroll] def publish (d : DecisionData) (kind : UInt8) (program : Pubkey) (slot : UInt64) : Writes :=
  Writes.put GovProposal.magicOff ((0x0000000150525647 : UInt64) ||| d.op.toUInt64 <<< 40 ||| kind.toUInt64 <<< 48) <|
  putPubkey GovProposal.realmOff d.dao <|
  Writes.put GovProposal.proposalIdOff d.number.toUInt64 <|
  putPubkey GovProposal.targetKeyOff d.target <|
  putPubkey GovProposal.receiptProgramOff program <|
  Writes.put GovProposal.newValueOff d.value <|
  Writes.put GovProposal.votingEndSlotOff slot <|
  Writes.put GovProposal.snapshotSupplyOff 0 <|
  Writes.put GovProposal.yesVotesOff 0 Writes.nil

structure NewTarget where
  decision : DecisionData
  kind : UInt8
  program : Pubkey

@[inline] def addTargetHandler (_ : UInt64) : Handler 1 (Fin count) 82 NewTarget Unit where
  targets := fun _ => receipt
  specs := decisionSpecs 424
  read := do
    let d ← readDecision
    Query.check (d.op == ADD_TARGET) bad
    let kind ← argByteAt 49
    Query.check (kind <= 2) bad
    Query.check ((← byte txn 387) == kind) bad
    let program ← argPubkey 50
    requirePubkeyFieldEqConst txn 388 program
    Query.check ((← tag txn 420) == 0) bad
    return ⟨d, kind, program⟩
  compute := fun t slot => decideAction t.decision slot
  fields := fun _ t slot _ => publish t.decision t.kind t.program slot
  event := fun t slot _ => ⟨0, t.decision.number.toUInt64, t.decision.value, slot, 0⟩

@[inline] def parameterHandler (_ : UInt64) : Handler 1 (Fin count) 49 DecisionData Unit where
  targets := fun _ => receipt
  specs := decisionSpecs 391
  read := do
    let d ← readDecision
    Query.check ((← tag txn 387) == 0) bad
    Query.check (d.op == SET_WEIGHT || d.op == SET_RATE) bad
    Query.check (d.op != SET_RATE || (d.target.w0 ||| d.target.w1 ||| d.target.w2 ||| d.target.w3) == 0) bad
    return d
  compute := decideAction
  fields := fun _ d slot _ => publish d 0 ⟨0,0,0,0⟩ slot
  event := fun d slot _ => ⟨d.op.toUInt64, d.number.toUInt64, d.value, slot, 0⟩

structure VetoData where
  decision : DecisionData
  prior : UInt64
  passed : UInt8
  kind : UInt8

@[inline] def revokeHandler (_ : UInt64) : Handler 1 (Fin count) 49 VetoData Unit where
  targets := fun _ => receipt
  specs := decisionSpecs 391
  read := do
    let d ← readDecision
    Query.check (d.op == VETO) bad
    Query.check ((← tag txn 387) == 0) bad
    Query.check ((← tag receipt GovProposal.magicOff) == GOV_PROP_MAGIC) bad
    Query.check (← same (.field receipt GovProposal.realmOff) (.field market 117)) bad
    requireKeyEqConst (.account receipt) d.target
    return ⟨d, ← word receipt GovProposal.proposalIdOff, ← byte receipt GovProposal.passedOff,
      ← byte receipt GovProposal.actionKindOff⟩
  compute := fun v slot =>
    Scalar.require (DecisionGov.revocable v.decision.result v.decision.status v.decision.number
      v.passed v.kind v.prior v.decision.value slot v.decision.expiry) bad
  fields := fun _ v _ _ =>
    Writes.put GovProposal.magicOff ((v.decision.previous &&& 0xffffff00ffffffff) ||| 0x200000000) Writes.nil
  event := fun v slot _ => ⟨3, v.decision.number.toUInt64, v.prior, slot, 0⟩

open DecisionGov.Adapter (seed check same) in
/-- The same derivation is used at allocation, publication and veto. The first
    64 bytes hold four seed descriptors, followed by the signer, address,
    bump, fixed four-byte tag and zero-extended little-endian number. -/
@[inline] def receiptSeeds (w program realm number expected : Ptr) : SolanaM Unit := do
  check (number != 0 && number <= 0xffffffff)
  storeU32 w 120 0x70727667 -- gvrp
  storeU64 w 128 number
  seed w 0 (w+120) 4
  seed w 16 realm 32
  seed w 32 (w+128) 8
  check ((← tryFindProgramAddress w 3 program (w+80) (w+112)) == 0)
  same (w+80) expected
  seed w 48 (w+112) 1
  seed w 64 w 4

open LeanSVM.AccountView in
/-- Anyone can pay for an empty PDA. Only the authenticated handlers can
    publish a proposal. No instruction deallocates or resets a receipt. -/
@[noinline] def reserveReceipt (input : Ptr) : SolanaM Unit := do
  let (payer,p,sys,ix,program) ← Input.parse3 input
  AccountView.requireNonDup payer
  AccountView.requireNonDup p
  AccountView.requireNonDup sys
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  DecisionGov.Adapter.check (ix.len == 41)
  DecisionGov.Adapter.check ((← loadU8 ix.ptr 0) == 4)
  let realm := ix.ptr+1
  DecisionGov.Adapter.check (((← loadU64 realm 0) ||| (← loadU64 realm 8) |||
    (← loadU64 realm 16) ||| (← loadU64 realm 24)) != 0)
  let w ← stackAlloc 136
  receiptSeeds w program realm (← loadU64 ix.ptr 33) (keyPtr p)
  DslCreateRecord.allocateRentExempt sys payer p program 144 (by decide) (w+64)

/-- Canonical external PDAs have variable-length seeds (up to five).
    Keep their original Lean-SVM derivation in a read-only guard before
    the handlers. Check every length used by that guard before any read. -/
@[noinline] def authenticate (input : Ptr) : SolanaM Unit := do
  let (v,e,f,s,t,p,ix,program) ← Input.parse6 input
  AccountView.requireNonDup v
  AccountView.requireNonDup e
  AccountView.requireNonDup f
  AccountView.requireNonDup s
  AccountView.requireNonDup t
  AccountView.requireNonDup p
  DecisionGov.Adapter.check ((← AccountView.dataLen f) == 354)
  DecisionGov.Adapter.check ((← AccountView.dataLen s) >= 102)
  DecisionGov.Adapter.check ((← AccountView.dataLen t) >= 391)
  DecisionGov.Adapter.check ((← AccountView.dataLen p) == 144)
  DecisionGov.Adapter.check ((← AccountView.lamports p) != 0)
  DecisionGov.Adapter.check (ix.len >= 1)
  -- Veto is a later ballot. The address is that of the original decision.
  let number ← if (← loadU8 ix.ptr 0) == VETO then
      AccountView.readDataU64 p 40
    else do pure (← AccountView.readDataU32 f 8).toUInt64
  let w ← stackAlloc 136
  receiptSeeds w program (AccountView.dataPtr f + 117) number (AccountView.keyPtr p)
  DecisionGov.Adapter.identities v e f s t

def handleAdd (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entry addTargetHandler getClockSlot bad i) Err.invalidArgument input)

def handleParameter (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entry parameterHandler getClockSlot bad i) Err.invalidArgument input)

def handleRevoke (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entry revokeHandler getClockSlot bad i) Err.invalidArgument input)

def rows : CheckedDispatch.OpcodeRows :=
  [(ADD_TARGET, handleAdd), (SET_WEIGHT, handleParameter), (SET_RATE, handleParameter), (VETO, handleRevoke)]

/-- The four decision rows share this entry after address authentication. -/
def decisions (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

def dispatch (input : Ptr) : SolanaM Unit := do
  if (← Input.numAccounts input) == 3 then
    return ← reserveReceipt input
  authenticate input
  decisions input

end Percolator.GovernanceModule
