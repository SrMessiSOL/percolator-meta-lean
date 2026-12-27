import Percolator.Incentives.Records
import Percolator.DecisionAudit.Veto
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.HandlerMeets

/-! The four market decisions after address authentication. Reservation and
    the checks of the external program addresses precede this interface. -/
set_option autoImplicit false
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule
open Percolator.GovernanceModule.Decision

svm_call Action (op : UInt8) accounts Percolator.GovernanceModule.Decision entry decisions opcode op
  records receipt : Percolator.Incentives.GovProposal

def Supported (op : UInt8) : Prop :=
  op = ADD_TARGET ∨ op = SET_WEIGHT ∨ op = SET_RATE ∨ op = VETO

def Rule (op : UInt8) (x : Call) (slot : UInt64) : Prop :=
  if op = ADD_TARGET then AddTargetAllowed x slot
  else if op = VETO then Veto.Allowed x slot
  else ParameterAllowed x slot

def Action.Allowed {op : UInt8} (d : Action op) : Prop :=
  d.metas.length = count ∧ d.Distinct ∧ Rule op d.inputs d.c.slot

/-- A publication records the DAO's decision, not the contents of the empty account. -/
def proposal (x : Call) (slot : UInt64) (kind : UInt8) (program : Pubkey) : Percolator.Incentives.GovProposal :=
  let m := decoded x
  { magic := 0x50525647, passed := 1, actionKind := m.op, targetKind := kind,
    pad := 0, realm := m.dao, proposalId := m.number.toUInt64, targetKey := m.target,
    receiptProgram := program, newValue := m.value, votingEndSlot := slot,
    snapshotSupply := 0, yesVotes := 0 }

def Action.expected {op : UInt8} (d : Action op) : Percolator.Incentives.GovProposal :=
  if op = VETO then { d.receipt.before with passed := 2 }
  else if op = ADD_TARGET then
    proposal d.inputs d.c.slot (byteArrayRead d.ix 49) (byteArrayReadPubkey d.ix 50)
  else proposal d.inputs d.c.slot 0 Pubkey.zero

/-- OnlyIf and Works on a Solana call including account serialization and commit. -/
def WhoCan : Prop := ∀ op, Supported op → ∀ d : Action op, d.ok ↔ d.Allowed

/-- All other accounts are unchanged. A veto changes only the recorded status. -/
def Effect : Prop := ∀ op, Supported op → ∀ d : Action op, d.ok →
  d.receipt.after = d.expected ∧ d.receipt.OnlyDataChanges ∧
  d.OnlyChanges [d.receipt.key] ∧ d.calls = []

/-- No successful decision is omitted by the six-account interface, and
    every supported operation has at least one successful call. -/
def DecisionPromises : Prop :=
  WhoCan ∧ Effect ∧ (∀ op, Supported op → Attempt.Exactly decisions op count) ∧
  ∀ op, Supported op → ∃ d : Action op, d.ok

end DecisionGov.Promises
