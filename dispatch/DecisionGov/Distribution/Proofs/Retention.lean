import DecisionGov.Distribution.Audit.Genesis
import DecisionGov.GenesisRetire
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslLifecycle

/-! The proposal write at index 2 of each Handler, given its successful read
    of the tail at 104 and a 112-byte record. A tally change may zero the
    last three padding bytes. The two keys and the snapshot must survive. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace DecisionGov.Distribution
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.HandlerCpiWriteback
open DecisionGov.GenesisVote Audit

private theorem readByte (d : ByteArray) (off k : Nat) (h : k < 8) :
    (u64ToLeBytes (byteArrayReadU64 d off))[k]? = some (byteArrayRead d (off + k)) := by
  let s : SvmState := {mem := fun i => byteArrayRead d (off + i.toNat)}
  have bytes (i : Nat) (hi : i < 8) : s.mem (0 + UInt64.ofNat i) = byteArrayRead d (off + i) := by
    simp [s, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  have word : s.readU64 0 = byteArrayReadU64 d off := by rfl
  rw [← word, u64ToLeBytes_readU64_get s 0 k h, bytes k h]

private theorem maskByte (w : UInt64) (k : Nat) (h : k < 5) :
    (u64ToLeBytes (w &&& 0xffffffffff))[k]? = (u64ToLeBytes w)[k]? := by
  have full (v : UInt8) : v &&& 255 = v := by
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_and]
    exact BitVec.and_allOnes
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simp [u64ToLeBytes, UInt64.shiftRight_and, UInt64.toUInt8_and] <;> exact full _

private theorem support_retains (d : ByteArray) (size : d.size = 112) (t : Tally) (tail : UInt64)
    (read : tail = byteArrayReadU64 d 104) :
    RetainsSnapshot d (DslLifecycle.applyWordsBytes d
      [(72, t.lo), (80, t.hi), (88, t.principal), (104, tail &&& 0xffffffffff)]) := by
  let out := DslLifecycle.applyWordsBytes d
    [(72, t.lo), (80, t.hi), (88, t.principal), (104, tail &&& 0xffffffffff)]
  have words : byteArrayReadPubkey out 8 = byteArrayReadPubkey d 8 ∧
      byteArrayReadPubkey out 40 = byteArrayReadPubkey d 40 ∧
      byteArrayReadU64 out 96 = byteArrayReadU64 d 96 ∧
      byteArrayReadU64 out 104 = (byteArrayReadU64 d 104 &&& 0xffffffffff) := by
    simp only [out, DslLifecycle.applyWordsBytes, UInt64.reduceToNat, read]
    dsl_read_back
  obtain ⟨cfg, prop, lo, hi⟩ := words
  have bytes (j : Nat) (jl : 96 ≤ j) (jh : j < 109) : byteArrayRead out j = byteArrayRead d j := by
    apply Option.some.inj
    by_cases low : j < 104
    · rw [show j = 96 + (j - 96) by omega, ← readByte out _ _ (by omega), lo, readByte _ _ _ (by omega)]
    · rw [show j = 104 + (j - 104) by omega, ← readByte out _ _ (by omega), hi,
        maskByte _ _ (by omega), readByte _ _ _ (by omega)]
  have count : byteArrayReadU32 out 97 = byteArrayReadU32 d 97 :=
    DslSubWordAndSize.byteArrayReadU32_congr fun i h => bytes _ (by omega) (by omega)
  have amount : byteArrayReadU64 out 101 = byteArrayReadU64 d 101 :=
    DslSubWordAndSize.byteArrayReadU64_congr fun i h => bytes _ (by omega) (by omega)
  refine ⟨DslLifecycle.applyWordsBytes_size _ _, ?_⟩
  intro c p s initial
  exact ⟨cfg.trans initial.1, prop.trans initial.2.1, count.trans initial.2.2.1,
    amount.trans initial.2.2.2⟩

private theorem castTail (x : Inputs (Fin BallotRoles.count)) (fresh back : Bool)
    (nonce expected : UInt64) (d : BallotData)
    (read : (castBallot fresh back nonce expected).read.eval x = .ok d) :
    d.proposalTail = byteArrayReadU64 (x.acct BallotRoles.proposal).data 104 := by
  change (readVote fresh back nonce expected).eval x = .ok d at read
  dsl_unpack readVote at read
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := read
  rfl

private theorem retireTail (x : Inputs (Fin Retire.count)) (d : Retirement)
    (read : (retireLive 0).read.eval x = .ok d) :
    d.proposalTail = byteArrayReadU64 (x.acct Retire.proposal).data 104 := by
  dsl_unpack retireLive at read
  obtain ⟨_, _, _, _, _, rfl⟩ := read
  rfl

open BallotRoles in
theorem castBallot_retainsSnapshot (x : Inputs (Fin count)) (fresh back : Bool)
    (nonce expected slot : UInt64) (d : BallotData) (b : BallotUpdate)
    (size : (x.acct proposal).data.size = 112)
    (read : (castBallot fresh back nonce expected).read.eval x = .ok d) :
    RetainsSnapshot (x.acct proposal).data (DslLifecycle.applyWordsBytes (x.acct proposal).data
      ((castBallot fresh back nonce expected).fields 2 d slot b).words) :=
  support_retains _ size b.support _ (castTail x fresh back nonce expected d read)

open Retire in
theorem retireLive_retainsSnapshot (x : Inputs (Fin count)) (slot : UInt64) (d : Retirement) (b : Retired)
    (size : (x.acct proposal).data.size = 112) (read : (retireLive 0).read.eval x = .ok d) :
    RetainsSnapshot (x.acct proposal).data (DslLifecycle.applyWordsBytes (x.acct proposal).data
      ((retireLive 0).fields 2 d slot b).words) :=
  support_retains _ size b.support _ (retireTail x d read)

end DecisionGov.Distribution
