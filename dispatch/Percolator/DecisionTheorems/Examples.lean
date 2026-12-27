import Percolator.DecisionAudit.Actions

/-! Concrete calls of all four decision rows. The keys are distinct fixtures
    for the post-authentication interface. External PDAs are tested in LiteSVM.
    The kernel checks the independent rules. WhoCan then gives successful calls. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.GovernanceModule.Decision

namespace Examples

private def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def pk (n : UInt64) := pubkeyToBytes (key n)
private def pad (n : Nat) := List.replicate n (0 : UInt8)
private def bytes (data : List UInt8) : ByteArray := ⟨data.toArray⟩

/-- Vault, ephemeral, market, approval, stored transaction, receipt. -/
private def metas : List TxAccMeta :=
  [⟨key 1, false⟩, ⟨key 2, false⟩, ⟨key 3, false⟩, ⟨key 4, false⟩, ⟨key 5, false⟩, ⟨key 6, true⟩]

private def payload (op : UInt8) : List UInt8 :=
  let target := if op = VETO then 6 else if op = SET_RATE then 0 else 10
  [op] ++ pk target ++ u64ToLeBytes (if op = VETO then 1 else 1000) ++ u64ToLeBytes 20 ++
    (if op = ADD_TARGET then [2] ++ pk 11 else [])

private def marketBytes := bytes (u64ToLeBytes 0x21358874bbbd5e1a ++ u32ToLeBytes 2 ++
  pad 40 ++ [2] ++ pad 64 ++ pk 8 ++ pad 37 ++ pk 4 ++ pad 136)

private def approvalBytes := bytes (u64ToLeBytes 0x21358874bbbd5e1a ++ pk 9 ++ u64ToLeBytes 7 ++
  [3] ++ pad 9 ++ u32ToLeBytes 1 ++ pk 8 ++ pad 8)

/-- Squads records exactly the payload passed into this attempt. -/
private def transaction (op : UInt8) := bytes (u64ToLeBytes 0xcfa20e5164a2faa8 ++ pk 9 ++
  pad 32 ++ u64ToLeBytes 7 ++ pad 3 ++ u32ToLeBytes 1 ++ [0, 2, 1, 1] ++ u32ToLeBytes 7 ++
  pk 1 ++ pk 2 ++ pk 6 ++ pk 7 ++ pk 3 ++ pk 4 ++ pk 5 ++ u32ToLeBytes 1 ++ [3] ++
  u32ToLeBytes 6 ++ [0, 1, 4, 5, 6, 2] ++ u32ToLeBytes (payload op).length.toUInt32 ++
  payload op ++ pad 4)

private def receiptBytes (op : UInt8) := bytes (if op = VETO then
  u32ToLeBytes GOV_PROP_MAGIC ++ [1, 2, 0, 0] ++ pk 8 ++ u64ToLeBytes 1 ++ pad 96
  else pad 144)

private def account (op : UInt8) (k : Pubkey) : ChainAcct :=
  let futarchy : Pubkey := ⟨0x9cc85aef75e10bd7, 0x98e5ae04e6ee0c4f, 0x912bca4adf225b12, 0x78661236e367c505⟩
  let squads : Pubkey := ⟨0x6823e247cec48106, 0x09af87c85e55b1b8, 0xf5a36cb6fb7efc2e, 0xa8b79cacd468bf2f⟩
  let owner := if k = key 3 then futarchy else if k = key 6 then key 7 else squads
  let data := if k = key 3 then marketBytes else if k = key 4 then approvalBytes else
    if k = key 5 then transaction op else if k = key 6 then receiptBytes op else ByteArray.empty
  ⟨k, owner, 10000000, data, false⟩

private def chain (op : UInt8) : Chain where
  accts k := if k ∈ metas.map TxAccMeta.key then some (account op k) else none
  slot := 10
  keysConsistent := by
    intro k a h
    split at h
    · cases h
      rfl
    · contradiction

private def exampleCall (op : UInt8)
    (fits : AgaveTxBounds (chain op) metas [key 1, key 2] (bytes (payload op)))
    (opcode : 0 < (bytes (payload op)).size ∧ byteArrayRead (bytes (payload op)) 0 = op) : Action op :=
  { c := chain op, pid := key 7, sg := [key 1, key 2], ix := bytes (payload op), metas,
    cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := by decide, fits, opcode,
    policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }

private def add : Action ADD_TARGET :=
  exampleCall ADD_TARGET ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

private def weight : Action SET_WEIGHT :=
  exampleCall SET_WEIGHT ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

private def rate : Action SET_RATE :=
  exampleCall SET_RATE ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

private def veto : Action VETO :=
  exampleCall VETO ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

private theorem addOK : add.Allowed := by
  refine ⟨by decide, by unfold Attempt.Distinct; decide +kernel, ?_⟩
  change AddTargetAllowed add.inputs add.c.slot
  dsimp only [AddTargetAllowed, Envelope, Accounts, Approval, Message, MayPublish]
  and_intros
  all_goals decide +kernel

private theorem weightOK : weight.Allowed := by
  refine ⟨by decide, by unfold Attempt.Distinct; decide +kernel, ?_⟩
  change ParameterAllowed weight.inputs weight.c.slot
  dsimp only [ParameterAllowed, Envelope, Accounts, Approval, Message, MayPublish]
  and_intros
  all_goals decide +kernel

private theorem rateOK : rate.Allowed := by
  refine ⟨by decide, by unfold Attempt.Distinct; decide +kernel, ?_⟩
  change ParameterAllowed rate.inputs rate.c.slot
  dsimp only [ParameterAllowed, Envelope, Accounts, Approval, Message, MayPublish]
  and_intros
  all_goals decide +kernel

private theorem vetoOK : veto.Allowed := by
  refine ⟨by decide, by unfold Attempt.Distinct; decide +kernel, ?_⟩
  change Veto.Allowed veto.inputs veto.c.slot
  dsimp only [Veto.Allowed, Envelope, Accounts, Approval, Message]
  and_intros
  all_goals decide +kernel

end Examples

open Examples in
theorem allowed_examples : ∀ op, Supported op → ∃ d : Action op, d.Allowed := by
  intro op supported
  rcases supported with rfl | rfl | rfl | rfl
  · exact ⟨add, addOK⟩
  · exact ⟨weight, weightOK⟩
  · exact ⟨rate, rateOK⟩
  · exact ⟨veto, vetoOK⟩

theorem action_examples (can : WhoCan) : ∀ op, Supported op → ∃ d : Action op, d.ok := by
  intro op supported
  obtain ⟨d, allowed⟩ := allowed_examples op supported
  exact ⟨d, (can op supported d).mpr allowed⟩

end DecisionGov.Promises
