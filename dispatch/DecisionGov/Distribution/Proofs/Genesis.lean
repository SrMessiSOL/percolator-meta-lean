import DecisionGov.Distribution.Audit.Genesis
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslLifecycle

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace DecisionGov.Distribution
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite Audit
open DecisionGov.GenesisVote

theorem register_fullAllocation (x : Inputs (Fin RegisterRoles.count)) (s : Snapshot)
    (read : (registerHandler 0).read.eval x = .ok s) : FullAllocation x s := by
  dsl_unpack registerHandler at read
  obtain ⟨_, cfg, _, _, dc, creator, filled, supply, rfl⟩ := read
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at filled
  exact ⟨cfg, dc, creator, filled.1, filled.2, rfl, rfl, supply⟩

theorem trigger_matchesVote (x : Inputs (Fin Trigger.count)) (d : TriggerData)
    (read : (triggerHandler 0).read.eval x = .ok d) : MatchesVote x := by
  dsl_unpack triggerHandler at read
  obtain ⟨_, _, cfg, _, _, _, _, proposal, entries, amount, _⟩ := read
  exact ⟨cfg, proposal, entries, amount⟩

private theorem read32_bit (a : ByteArray) (off i : Nat) (h : i < 32) :
    (byteArrayReadU32 a off).toBitVec.getLsbD i =
      (byteArrayRead a (off + i / 8)).toBitVec.getLsbD (i % 8) := by
  simp only [byteArrayReadU32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have cases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i := by omega
  rcases cases with h0 | h1 | h2 | h3
  · rw [show i / 8 = 0 by omega, show i % 8 = i by omega]
    simp [h, h0, show i < 16 by omega, show i < 24 by omega]
  · rw [show i / 8 = 1 by omega, show i % 8 = i - 8 by omega, BitVec.getLsbD_of_ge _ i (by omega)]
    simp [h, show ¬(i < 8) by omega, h1.2, show i < 24 by omega, show i - 8 < 8 by omega]
  · rw [show i / 8 = 2 by omega, show i % 8 = i - 16 by omega]
    simp [h, show ¬(i < 8) by omega, show ¬(i < 16) by omega, h2.2, show i - 16 < 8 by omega,
      BitVec.getLsbD_of_ge (byteArrayRead a off).toBitVec i (by omega),
      BitVec.getLsbD_of_ge (byteArrayRead a (off + 1)).toBitVec (i - 8) (by omega)]
  · rw [show i / 8 = 3 by omega, show i % 8 = i - 24 by omega]
    simp [h, show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
      show i - 24 < 8 by omega, BitVec.getLsbD_of_ge (byteArrayRead a off).toBitVec i (by omega),
      BitVec.getLsbD_of_ge (byteArrayRead a (off + 1)).toBitVec (i - 8) (by omega),
      BitVec.getLsbD_of_ge (byteArrayRead a (off + 2)).toBitVec (i - 16) (by omega)]

private theorem read64_bit (a : ByteArray) (off i : Nat) (h : i < 64) :
    (byteArrayReadU64 a off).toBitVec.getLsbD i =
      (byteArrayRead a (off + i / 8)).toBitVec.getLsbD (i % 8) := by
  simp only [byteArrayReadU64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases low : i < 32
  · simpa [h, low] using read32_bit a off i low
  · rw [BitVec.getLsbD_of_ge _ i (by omega)]
    simpa [h, low, show i - 32 < 32 by omega, show off + 4 + (i - 32) / 8 = off + i / 8 by omega,
      show (i - 32) % 8 = i % 8 by omega] using read32_bit a (off + 4) (i - 32) (by omega)

private theorem unpackSnapshot (a : ByteArray) (entries : UInt32) (amount : UInt64)
    (lo : byteArrayReadU64 a 96 = ((entries.toUInt64 <<< 8) ||| (amount <<< 40)))
    (hi : byteArrayReadU64 a 104 = amount >>> 24) :
    byteArrayReadU32 a 97 = entries ∧ byteArrayReadU64 a 101 = amount := by
  have bits (n : Nat) (h : n < 64) := (read64_bit a 96 n h).symm.trans
    (congrArg (fun w : UInt64 => w.toBitVec.getLsbD n) lo)
  constructor
  · apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [read32_bit _ _ _ h, show 97 + i / 8 = 96 + (i + 8) / 8 by omega,
      show i % 8 = (i + 8) % 8 by omega, bits (i + 8) (by omega)]
    simp [h, show i + 8 < 64 by omega, show i + 8 < 40 by omega]
  · apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [read64_bit _ _ _ h]
    by_cases low : i < 24
    · rw [show 101 + i / 8 = 96 + (i + 40) / 8 by omega,
        show i % 8 = (i + 40) % 8 by omega, bits (i + 40) (by omega)]
      simp [h, show i + 40 < 64 by omega]
    · rw [show 101 + i / 8 = 104 + (i - 24) / 8 by omega,
        show i % 8 = (i - 24) % 8 by omega, ← read64_bit _ _ _ (by omega), hi]
      simp [show 24 + (i - 24) = i by omega]

open RegisterRoles in
theorem register_recordsVote (x : Inputs (Fin count)) (s : Snapshot) (keys : Pubkey × Pubkey)
    (d : ByteArray) (sz : d.size = 112)
    (read : (GenesisVote.writeProposal s).read.eval x = .ok keys) :
    VoteSnapshot (x.key cfg) (x.key distProposal) s (DslLifecycle.applyWordsBytes d
      ((GenesisVote.writeProposal s).fields 0 keys 0 ()).words) := by
  dsl_unpack GenesisVote.writeProposal at read
  subst keys
  let out := DslLifecycle.applyWordsBytes d
    ((GenesisVote.writeProposal s).fields 0 (x.key cfg, x.key distProposal) 0 ()).words
  suffices h : byteArrayReadPubkey out 8 = x.key cfg ∧ byteArrayReadPubkey out 40 = x.key distProposal ∧
      byteArrayReadU64 out 96 = ((s.entries.toUInt64 <<< 8) ||| (s.amount <<< 40)) ∧
      byteArrayReadU64 out 104 = s.amount >>> 24 from
    ⟨h.1, h.2.1, unpackSnapshot out s.entries s.amount h.2.2.1 h.2.2.2⟩
  simp only [out, GenesisVote.writeProposal, DslLifecycle.applyWordsBytes, Writes.put, Writes.nil,
    putPubkey, UInt64.reduceAdd, UInt64.reduceToNat]
  dsl_read_back

/-- Composing the reads requires only that the vote record retains the
    registered addresses and snapshot. Neither tallies nor the full proposal
    bytes are assumed constant. -/
theorem trigger_fullAllocation (r : Inputs (Fin RegisterRoles.count)) (t : Inputs (Fin Trigger.count))
    (s : Snapshot) (d : TriggerData)
    (registered : (registerHandler 0).read.eval r = .ok s)
    (retained : VoteSnapshot (r.key RegisterRoles.cfg) (r.key RegisterRoles.distProposal) s
      (t.acct Trigger.proposal).data)
    (triggered : (triggerHandler 0).read.eval t = .ok d) :
    t.key Trigger.cfg = r.key RegisterRoles.cfg ∧ t.key Trigger.distProp = r.key RegisterRoles.distProposal ∧
    byteArrayReadU32 (t.acct Trigger.distProp).data 84 = byteArrayReadU32 (r.acct RegisterRoles.distProposal).data 80 ∧
    byteArrayReadU64 (t.acct Trigger.distProp).data 88 = byteArrayReadU64 (r.acct RegisterRoles.distCfg).data 112 := by
  obtain ⟨_, _, _, _, capacity, _, _, supply⟩ := register_fullAllocation r s registered
  obtain ⟨cfg, prop, entries, amount⟩ := retained
  obtain ⟨cfg', prop', entries', amount'⟩ := trigger_matchesVote t d triggered
  exact ⟨cfg'.symm.trans cfg, prop'.trans prop, entries'.trans (entries.trans capacity),
    amount'.trans (amount.trans supply)⟩

end DecisionGov.Distribution
