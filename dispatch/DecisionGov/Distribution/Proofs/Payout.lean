import DecisionGov.Distribution.Audit.Payout
import DecisionGov.Distribution.Impl.Payout
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslLifecycle

/-! Payout decisions and the Handler's access bounds. The CPU instruction
    stream, config-address syscall and SPL execution are outside this model. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace DecisionGov.Distribution
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Audit.Payout
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.VerifiedHandler

theorem payout_saturates (s w : UInt64) :
    (payoutDeadline s w).toNat = deadline s w := by
  have hs := s.toNat_lt
  have hw := w.toNat_lt
  unfold payoutDeadline deadline
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  split
  · simp only [UInt64.toNat_ofNat]
    omega
  · rw [UInt64.toNat_add]
    omega

theorem claim_iff (i n : UInt32) (v : PayoutData) (slot paid : UInt64) :
    ((claimHandler i).compute (n, v) slot).eval = .ok paid ↔
    ClaimAllowed v.sealSlot v.window slot i n v.amount ∧ paid = v.amount := by
  change (claimAmount i n v slot).eval = .ok paid ↔ _
  simp [ClaimAllowed, claimAmount, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    Scalar.eval_ok_pure, UInt64.lt_iff_toNat_lt, payout_saturates, and_assoc]
  grind

theorem burn_iff (v : PayoutData) (slot burnt : UInt64) :
    ((burnHandler slot).compute v slot).eval = .ok burnt ↔
    BurnAllowed v.sealSlot v.window slot ∧ burnt = v.amount := by
  change (burnAmount v slot).eval = .ok burnt ↔ _
  simp [BurnAllowed, burnAmount, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    Scalar.eval_ok_pure, UInt64.le_iff_toNat_le, payout_saturates]
  grind

theorem consumed_entry_rejected (i n : UInt32) (s w slot paid : UInt64) :
    ((claimHandler i).compute (n, ⟨s, w, 0⟩) slot).eval ≠ .ok paid := by
  simp [claim_iff, ClaimAllowed]

theorem payout_entry_offset (i : UInt32) :
    (payoutEntry i).toNat = 104 + 40 * i.toNat := by
  have hi := i.toNat_lt
  simp only [payoutEntry, UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64,
    UInt64.toNat_ofNat]
  omega

private theorem entry_end (i : UInt32) (n : UInt64) (h : n.toNat ≤ 40) :
    (payoutEntry i + n).toNat = 104 + 40 * i.toNat + n.toNat := by
  have hi := i.toNat_lt
  rw [UInt64.toNat_add, payout_entry_offset, Nat.mod_eq_of_lt]
  omega

open ClaimRoles in
theorem claim_authorized (x : Inputs (Fin count)) (i n : UInt32) (v : PayoutData)
    (slot paid : UInt64)
    (ok : (claimHandler i).toUpdateN.read.eval x = .ok (n, v))
    (computed : ((claimHandler i).compute (n, v) slot).eval = .ok paid) :
    ClaimAuthorized x i slot paid := by
  obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff (claimHandler i).specs
    (claimHandler i).errAlias (claimHandler i).distinct (claimHandler i).read x (n, v)).mp ok
  have sig := (sat (recipient, {signer := true}) (by dsl_mem)).signer rfl
  have allowed := (claim_iff ..).mp computed
  dsimp only [claimHandler, checkPayoutAccount] at read
  dsl_unpack claimHandler at read
  simp [requireKeyEqConst_eval_ok_iff, requirePubkeyFieldNonZero_eval_ok_iff,
    Key.get, payout_entry_offset, entry_end i 32 (by decide)] at read
  obtain ⟨_, ⟨tk, won, source, owner, mint, live, _⟩, winner, _, entry, destKey, rfl, rfl⟩ := read
  obtain ⟨can, rfl⟩ := allowed
  exact ⟨sig, won, winner, source, entry, destKey, owner.trans tk, live, mint, rfl, can⟩

open BurnRoles in
theorem burn_authorized (x : Inputs (Fin count)) (v : PayoutData) (slot burnt : UInt64)
    (ok : (burnHandler slot).toUpdateN.read.eval x = .ok v)
    (computed : ((burnHandler slot).compute v slot).eval = .ok burnt) :
    BurnAuthorized x slot burnt := by
  obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff (burnHandler slot).specs
    (burnHandler slot).errAlias (burnHandler slot).distinct (burnHandler slot).read x v).mp ok
  have sig := (sat (cranker, {signer := true}) (by dsl_mem)).signer rfl
  have allowed := (burn_iff ..).mp computed
  dsimp only [burnHandler, checkPayoutAccount] at read
  dsl_unpack burnHandler at read
  simp [requireKeyEqConst_eval_ok_iff, requirePubkeyFieldNonZero_eval_ok_iff, Key.get] at read
  obtain ⟨_, ⟨tk, won, source, owner, isMint, _⟩, mintKey, rfl⟩ := read
  exact ⟨sig, won, source, owner.trans tk, isMint, mintKey, allowed.2, allowed.1⟩

theorem claim_effect (i n : UInt32) (v : PayoutData) (slot paid : UInt64)
    (ok : ((claimHandler i).compute (n, v) slot).eval = .ok paid) :
    ∃ off value, ((claimHandler i).fields 0 (n, v) slot paid).words = [(off, value)] ∧
      ClaimEffect i v.amount paid off.toNat value := by
  exact ⟨payoutEntry i + 32, 0, rfl, ((claim_iff ..).mp ok).2, entry_end i 32 (by decide), rfl⟩

theorem claim_consumption (i n : UInt32) (v : PayoutData) (slot paid : UInt64)
    (d : ByteArray) (fit : 104 + 40 * i.toNat + 40 ≤ d.size) :
    ClaimConsumption i d (DslLifecycle.applyWordsBytes d
      ((claimHandler i).fields 0 (n, v) slot paid).words) := by
  simp only [ClaimConsumption, claimHandler, Writes.put, Writes.nil, DslLifecycle.applyWordsBytes,
    entry_end i 32 (by decide), UInt64.reduceToNat]
  refine ⟨HandlerContract.patch_size .., ?_, ?_⟩
  · dsl_read_back
  · intro j hj
    constructor
    · dsl_read_back
    · intro ne
      have distinct : j.toNat ≠ i.toNat := fun h => ne (UInt32.toNat_inj.mp h)
      exact HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by omega) (by omega)

/-- Rebase the checked store to the start of the proposal.
    The resulting write is exactly the one specified by the Handler. -/
theorem claim_emit (i n : UInt32) (v : PayoutData) (slot paid : UInt64)
    (base : Ptr) (done : SolanaM Unit) (st : SvmState)
    (lo : 0x400000000 ≤ (base + (payoutEntry i + 32)).toNat)
    (hi : (base + (payoutEntry i + 32)).toNat + 8 < 2 ^ 64) :
    (do let dst ← inputAddr (base + (payoutEntry i + 32)) 8
        (Writes.put 0 0 Writes.nil).emit dst done : SolanaM Unit) st =
      ((claimHandler i).fields 0 (n, v) slot paid).emit base done st := by
  simp only [Bind.bind, SolanaM.bind, inputAddr_ok (room := 8) lo hi, claimHandler, Writes.put, Writes.nil, storeU64,
    UInt64.add_zero]

theorem burn_safe (now : UInt64) : (burnHandler now).toUpdateN.Safe := by
  dsl_safe burnHandler now

theorem burn_bounded (now : UInt64) : (burnHandler now).toUpdateN.Bounded := by
  dsl_bounded burnHandler now

theorem claim_safe (i : UInt32) : (claimHandler i).toUpdateN.Safe := by
  let h := claimHandler i
  refine h.safe (tSpecs := fun _ =>
      { owner := .program, writable := true, minSize := payoutEntry i + 40, magic := some (0, 0x3150525054534944) })
    ?_ ?_ ?_ ?_ ?_
  · intro a b ne
    exact False.elim (ne (Subsingleton.elim ..))
  · intro j
    dsl_mem
  · intro j
    rfl
  · intro j
    rfl
  · intro x a slot b _ _ _ _ _ j
    simp only [h, claimHandler, Writes.put, Writes.nil, HandlerContract.Contract.Fits]
    intro f mem
    simp only [List.mem_singleton] at mem
    subst f
    dsimp
    rw [entry_end i 32 (by decide), entry_end i 40 (by decide)]
    simp only [UInt64.toNat_ofNat]
    omega

theorem claim_bounded (i : UInt32) : (claimHandler i).toUpdateN.Bounded := by
  refine (claimHandler i).bounded ?wf (fun x _ sat _ => ?read)
  case wf =>
    dsl_each (first | decide | (simp [VerifiedHandler.AccountSpec.WellFormed, entry_end i 40 (by decide)]))
  case read =>
    dsimp only [claimHandler]
    dsl_unfold_queries
    svm_query_bounds [claimHandler]
    all_goals first | dsl_in_spec sat | (apply fits_of_specs sat; case mem => dsl_mem)
    all_goals first | decide | (simp [entry_end i 32 (by decide), entry_end i 40 (by decide),
      payout_entry_offset] <;> omega)

end DecisionGov.Distribution
