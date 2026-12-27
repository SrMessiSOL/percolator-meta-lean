import DecisionGov.GenesisCreate
import DecisionGov.GenesisTrigger

/-! The two boundaries between Genesis Vote and Distribution. Registration
    binds the entire supply. Trigger must see the same proposal, entry count
    and total. This does not hash individual recipients or model CPI success. -/
set_option autoImplicit false
namespace DecisionGov.Distribution.Audit
open LeanSVM LeanSVM.Verify DecisionGov.GenesisVote

open RegisterRoles in
def FullAllocation (x : Query.Inputs (Fin count)) (s : Snapshot) : Prop :=
  let p := (x.acct distProposal).data
  byteArrayReadPubkey (x.acct cfg).data 72 = x.key distCfg ∧
  byteArrayReadPubkey p 8 = x.key distCfg ∧ byteArrayReadPubkey p 48 = x.key payer ∧
  s.entries ≠ 0 ∧ s.entries = byteArrayReadU32 p 80 ∧ s.entries = byteArrayReadU32 p 84 ∧
  s.amount = byteArrayReadU64 p 88 ∧ s.amount = byteArrayReadU64 (x.acct distCfg).data 112

/-- Only these fields must survive voting. Tallies may change. -/
def VoteSnapshot (cfg distProposal : Pubkey) (s : Snapshot) (vote : ByteArray) : Prop :=
  byteArrayReadPubkey vote 8 = cfg ∧ byteArrayReadPubkey vote 40 = distProposal ∧
  byteArrayReadU32 vote 97 = s.entries ∧ byteArrayReadU64 vote 101 = s.amount

def RetainsSnapshot (before after : ByteArray) : Prop :=
  after.size = before.size ∧ ∀ cfg dist s, VoteSnapshot cfg dist s before → VoteSnapshot cfg dist s after

open Trigger in
def MatchesVote (x : Query.Inputs (Fin count)) : Prop :=
  let vote := (x.acct proposal).data
  let p := (x.acct distProp).data
  byteArrayReadPubkey vote 8 = x.key cfg ∧ x.key distProp = byteArrayReadPubkey vote 40 ∧
  byteArrayReadU32 p 84 = byteArrayReadU32 vote 97 ∧ byteArrayReadU64 p 88 = byteArrayReadU64 vote 101

end DecisionGov.Distribution.Audit
