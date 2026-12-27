import Percolator.DecisionAudit.Authentication
import LeanSVM.Verify.Footprint
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.ExactAccounts

/-! Compose lean-svm's primitive write footprints and quiet-call proofs.
    The offsets are inferred from the implementation at each call site.
    Moving any store or address output outside the allocated region must
    fail its closed `Within` check. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator.GovernanceModule

private abbrev region := inSpan (STACK_MEM_HI - 320) 320
private abbrev mid := STACK_MEM_HI - 136
private abbrev bot := STACK_MEM_HI - 320

variable {α β : Type} {sp stop : UInt64}

private def Framed (pre post : UInt64) (m : SolanaM α) : Prop :=
  ∀ s a t, s.stackSp = pre → m s = .ok a t →
    t.stackSp = post ∧ memEqOutside t.mem s.mem region ∧
    t.slot = s.slot ∧ t.cpiTrace = s.cpiTrace ∧ SameRecord s t

private theorem step {m : SolanaM α} {f : α → SolanaM β}
    (hm : Framed sp sp m) (hf : ∀ a, Framed sp stop (f a)) : Framed sp stop (m >>= f) := by
  intro s a t hs run
  obtain ⟨v, u, first, last⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hu, mem, slot, trace, record⟩ := hm s v u hs first
  obtain ⟨ht, mem', slot', trace', record'⟩ := hf v u a t hu last
  exact ⟨ht, fun x h => (mem' x h).trans (mem x h), slot'.trans slot,
    trace'.trans trace, record.trans record'⟩

private theorem unchanged {m : SolanaM α} (h : PureM m) : Framed sp sp m := by
  intro s a t hs run
  rw [h s a t run]
  exact ⟨hs, fun _ _ => rfl, rfl, rfl, .refl _⟩

private theorem alloc {n ptr : UInt64} {f : Ptr → SolanaM α}
    (aligned : sp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) = ptr)
    (hf : Framed ptr stop (f ptr)) : Framed sp stop (stackAlloc n >>= f) := by
  intro s a t hs run
  obtain ⟨p, u, first, last⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp first
  rw [hs, aligned] at hp
  subst p
  obtain ⟨ht, mem, slot, trace, record⟩ := hf _ a t rfl last
  exact ⟨ht, mem, slot, trace, SameRecord.trans (t := { s with stackSp := ptr })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ record⟩

private def Within (p n : UInt64) : Prop :=
  bot.toNat ≤ p.toNat ∧ p.toNat + n.toNat ≤ bot.toNat + (320 : UInt64).toNat ∧
  p.toNat + n.toNat ≤ 2 ^ 64

private theorem inside {p n : UInt64} (h : Within p n) {x : Ptr} (a : inSpan p n x) : region x :=
  ⟨Nat.le_trans h.1 a.1, Nat.lt_of_lt_of_le a.2 h.2.1⟩

private theorem word (p off v : UInt64) (h : Within (p + off) 8 := by unfold Within; decide) :
    Framed sp sp (storeU64 p off v) := by
  intro s a t hs run
  have mem := WritesWithin.storeU64 p off v h.2.2 s a t run
  have quiet := Quiet.storeU64 p off v s a t run
  cases run
  exact ⟨hs, fun x hx => mem x fun i => hx (inside h i), rfl, rfl, quiet⟩

private theorem tag (p off : UInt64) (v : UInt32) (h : Within (p + off) 4 := by unfold Within; decide) :
    Framed sp sp (storeU32 p off v) := by
  intro s a t hs run
  have mem := WritesWithin.storeU32 p off v h.2.2 s a t run
  have quiet := Quiet.storeU32 p off v s a t run
  cases run
  exact ⟨hs, fun x hx => mem x fun i => hx (inside h i), rfl, rfl, quiet⟩

private theorem find (p n key addr bump : UInt64) (ha : Within addr 32 := by unfold Within; decide)
    (hb : Within bump 1 := by unfold Within; decide) :
    Framed sp sp (tryFindProgramAddress p n key addr bump) := by
  intro s a t hs run
  have mem := WritesWithin.tryFindProgramAddress p n key addr bump ha.2.2 s a t run
  exact ⟨(tryFindProgramAddress_preservesStackSp _ _ _ _ _ _ _ _ run).trans hs,
    fun x hx => mem x fun i => hx (i.elim (inside ha) (inside hb)),
    (tryFindProgramAddress_preservesMeta _ _ _ _ _ _ _ _ run).1,
    PreservesCpiTrace.tryFindProgramAddress _ _ _ _ _ _ _ _ run,
    Quiet.tryFind _ _ _ _ _ _ _ _ run⟩

private theorem descriptor (p off ptr len : UInt64) (lo : Within (p + off) 8 := by unfold Within; decide)
    (hi : Within (p + (off + 8)) 8 := by unfold Within; decide) : Framed sp sp (Adapter.seed p off ptr len) :=
  step (word _ _ _ lo) fun _ => word _ _ _ hi

private theorem checkKey (a b : Ptr) : Framed sp sp (Adapter.same a b) :=
  step (unchanged (PureM.pubkeyEq _ _)) fun _ => unchanged (PureM.require _ _)

private theorem address (p n key expected : UInt64) (ha : Within (p + 80) 32 := by unfold Within; decide)
    (hb : Within (p + 112) 1 := by unfold Within; decide) : Framed sp sp (Adapter.requirePda p n key expected) :=
  step (find _ _ _ _ _ ha hb) fun _ =>
  step (unchanged (PureM.require _ _)) fun _ => checkKey _ _

private theorem guard (c : Bool) : Framed sp sp (Adapter.check c) :=
  unchanged (PureM.require _ _)

private theorem receiptFrame (program realm number expected : Ptr) :
    Framed mid mid (receiptSeeds mid program realm number expected) := by
  unfold receiptSeeds
  exact step (guard _) fun _ =>
    step (tag _ _ _) fun _ =>
    step (word _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (find _ _ _ _ _) fun _ =>
    step (guard _) fun _ =>
    step (checkKey _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    descriptor _ _ _ _

/-- One stack allocation followed by the six address checks. -/
private theorem identitiesFrame (v e f s t : AccountView) :
    Framed mid bot (Adapter.identities v e f s t) := by
  unfold Adapter.identities
  refine alloc (ptr := bot) (by decide) ?_
  dsimp only
  exact
    step (word _ _ _) fun _ =>
    step (word _ _ _) fun _ =>
    step (word _ _ _) fun _ =>
    step (word _ _ _) fun _ =>
    step (word _ _ _) fun _ =>
    step (word _ _ _) fun _ =>
    step (word _ _ _) fun _ =>
    step (word _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (address _ _ _ _) fun _ =>
    step (unchanged (PureM.loadU8 _ _)) fun _ =>
    step (unchanged (PureM.readDataU8 _ _)) fun _ =>
    step (guard _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (address _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (address _ _ _ _) fun _ =>
    step (unchanged (PureM.loadU8 _ _)) fun _ =>
    step (unchanged (PureM.readDataU8 _ _)) fun _ =>
    step (guard _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (address _ _ _ _) fun _ =>
    step (unchanged (PureM.loadU8 _ _)) fun _ =>
    step (unchanged (PureM.readDataU8 _ _)) fun _ =>
    step (guard _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (address _ _ _ _) fun _ =>
    step (unchanged (PureM.loadU8 _ _)) fun _ =>
    step (unchanged (PureM.readDataU8 _ _)) fun _ =>
    step (guard _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (descriptor _ _ _ _) fun _ =>
    step (address _ _ _ _) fun _ =>
    step (unchanged (PureM.loadU8 _ _)) fun _ =>
    step (unchanged (PureM.readDataU8 _ _)) fun _ =>
    guard _

private theorem authenticateFrame (input : Ptr) :
    Framed STACK_MEM_HI bot (authenticate input) := by
  unfold authenticate
  refine step (unchanged (PureM.parse6 _)) ?_
  rintro ⟨v,e,f,s,t,p,ix,program⟩
  refine
    step (unchanged (PureM.requireNonDup _ _)) fun _ =>
    step (unchanged (PureM.requireNonDup _ _)) fun _ =>
    step (unchanged (PureM.requireNonDup _ _)) fun _ =>
    step (unchanged (PureM.requireNonDup _ _)) fun _ =>
    step (unchanged (PureM.requireNonDup _ _)) fun _ =>
    step (unchanged (PureM.requireNonDup _ _)) fun _ =>
    step (unchanged (PureM.dataLen _)) fun _ =>
    step (guard _) fun _ =>
    step (unchanged (PureM.dataLen _)) fun _ =>
    step (guard _) fun _ =>
    step (unchanged (PureM.dataLen _)) fun _ =>
    step (guard _) fun _ =>
    step (unchanged (PureM.dataLen _)) fun _ =>
    step (guard _) fun _ =>
    step (unchanged (PureM.lamports _)) fun _ =>
    step (guard _) fun _ =>
    step (guard _) fun _ =>
    step (unchanged (PureM.loadU8 _ _)) ?_
  intro op
  have tail (number : UInt64) : Framed STACK_MEM_HI bot (do
      let w ← stackAlloc 136
      receiptSeeds w program (AccountView.dataPtr f + 117) number (AccountView.keyPtr p)
      Adapter.identities v e f s t) := by
    refine alloc (ptr := mid) (by decide) ?_
    exact step (receiptFrame _ _ _ _) fun _ => identitiesFrame _ _ _ _ _
  dsimp only
  split
  · exact step (unchanged (PureM.readDataU64 _ _)) fun _ => tail _
  · exact step (unchanged (PureM.readDataU32 _ _)) fun _ =>
      step (unchanged (PureM.pure _)) fun _ => tail _

theorem authenticationFrame : AuthenticationFrame := fun _ d t h =>
  authenticateFrame ACC_MEM_LO d.start () t rfl h

private theorem pointers {op : UInt8} (d : Attempt dispatch op 0)
    (valid : ValidSerializedInput d.start ACC_MEM_LO (txAccSpecs d.c d.metas d.sg)
      (UInt64.ofNat d.ix.size)) (six : 6 ≤ d.metas.length)
    (full : d.start.mem (accPtr ACC_MEM_LO (txAccSpecs d.c d.metas d.sg) 2) = ABI.nonDupMarker) :
    let specs := txAccSpecs d.c d.metas d.sg
    AboveReceiptBuffer mid (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat d.ix.size) ∧
    AboveReceiptBuffer mid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + 117) ∧
    AboveReceiptBuffer mid (AccountView.keyPtr (accPtr ACC_MEM_LO specs 5)) := by
  intro specs
  have enough : 6 ≤ specs.length := by rw [show specs.length = d.metas.length from txAccSpecs_length ..]; exact six
  have high : mid.toNat + 136 ≤ ACC_MEM_LO.toNat := by decide
  have limit : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + d.ix.size + 32 < 2 ^ 64 := d.fits.2.2
  have eight : (8 : UInt64).toNat = 8 := rfl
  have after : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs :=
    valid.accPtr_toNat (Nat.le_refl _)
  have h2 : 2 < specs.length := by omega
  have h5 : 5 ≤ specs.length := by omega
  have full2 := nonDup_of_marker_on_validInput valid h2 full
  have info := serializeTx_slot_info d.c d.metas d.sg d.ix d.pid d.fits
    (j := 2) (by omega) full2
  have mkt : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 2).toNat := info.1
  have upper : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (d.c.acctOrEmpty
      (d.metas[2]'(by omega)).key).data.size + 10240 < 2 ^ 64 := info.2.1
  have key : (accPtr ACC_MEM_LO specs 5).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs 5 :=
    valid.accPtr_toNat h5
  have room := accOffsetNat_le_total h5
  unfold AboveReceiptBuffer
  refine ⟨?_, ?_, ?_⟩
  · have ix : (afterAccsPtr ACC_MEM_LO specs + 8).toNat =
        (afterAccsPtr ACC_MEM_LO specs).toNat + 8 := u64_add_toNat_noWrap (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  · change _ ≤ (accPtr ACC_MEM_LO specs 2 + 88 + 117).toNat ∧
      (accPtr ACC_MEM_LO specs 2 + 88 + 117).toNat + 32 ≤ _
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h117 : (117 : UInt64).toNat = 117 := rfl
    have data : (accPtr ACC_MEM_LO specs 2 + 88).toNat =
        (accPtr ACC_MEM_LO specs 2).toNat + 88 := u64_add_toNat_noWrap (by omega)
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  · change _ ≤ (accPtr ACC_MEM_LO specs 5 + 8).toNat ∧ (accPtr ACC_MEM_LO specs 5 + 8).toNat + 32 ≤ _
    rw [u64_add_toNat_noWrap (by omega)]
    omega

private theorem authenticatedKey (bound : ReceiptBound) (s t : SvmState) (sp : s.stackSp = STACK_MEM_HI)
    (v e f a tx p program n : UInt64)
    (hp : AboveReceiptBuffer mid program)
    (hr : AboveReceiptBuffer mid (AccountView.dataPtr f + 117))
    (hk : AboveReceiptBuffer mid (AccountView.keyPtr p))
    (ran : (do
      let w ← stackAlloc 136
      receiptSeeds w program (AccountView.dataPtr f + 117) n (AccountView.keyPtr p)
      Adapter.identities v e f a tx : SolanaM Unit) s = .ok () t) :
    (n ≠ 0 ∧ n ≤ 0xffffffff) ∧
    ∃ bump, tryFindPda ([103, 118, 114, 112] ++ s.readBytes (AccountView.dataPtr f + 117) 32 ++ u64ToLeBytes n)
      (s.readBytes program 32) = some (s.readBytes (AccountView.keyPtr p) 32, bump) := by
  obtain ⟨w, u, alloc, rest⟩ := (bind_ok_iff ..).mp ran
  obtain ⟨hw, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [sp] at hw
  have he : w = mid := hw
  subst w
  obtain ⟨_, z, ring, _⟩ := (bind_ok_iff ..).mp rest
  have exactKey := bound mid _ _ _ _ _ z (by decide) (by decide) hp hr hk ring
  simp only [SvmState.readBytes_eq_memReadBytes] at exactKey ⊢
  exact exactKey

theorem authenticationAddress (bound : ReceiptBound) : AuthenticationAddress := by
  intro op d t run
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have valid := validSerializedInput_of_mem_eq same
    (serializeTx_valid_input_of_bounds d.c d.metas d.sg d.ix d.pid d.fits)
  unfold authenticate at run
  obtain ⟨⟨v,e,f,a,tx,p,ix,prog⟩, u, parsed, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, six, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := valid.parse6_ok parsed
  rw [txAccSpecs_length] at six
  dsimp only at run ⊢
  obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, full, run⟩ := SvmPeel.bind_pureM_ok run
  have fmark := ((AccountView.requireNonDup_ok_iff ..).mp full).1
  obtain ⟨hp, hr, hk⟩ := pointers d valid six fmark
  obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨len0, run⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_dataLen_ok run)
  obtain ⟨len1, run⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_dataLen_ok run)
  obtain ⟨len2, run⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_dataLen_ok run)
  obtain ⟨len3, run⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_dataLen_ok run)
  have run := (SvmPeel.bind_require_ok (SvmPeel.bind_rawLoadU64_ok run)).2
  have run := SvmPeel.bind_loadU8_ok (SvmPeel.bind_require_ok run).2
  have read := serializeTx_ix_byte d.c d.metas d.sg d.ix d.pid d.fits.2.2 d.opcode.1
  have first : d.start.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs d.c d.metas d.sg) + 8 + 0) = op :=
    read.trans d.opcode.2
  rw [first] at run
  refine ⟨six, beq_iff_eq.mp len0, of_decide_eq_true len1, of_decide_eq_true len2,
    beq_iff_eq.mp len3, ?_⟩
  let spec := txAccSpecs d.c d.metas d.sg
  let acc := accPtr ACC_MEM_LO spec
  let program := afterAccsPtr ACC_MEM_LO spec + 8 + UInt64.ofNat d.ix.size
  have useKey := authenticatedKey bound d.start t rfl (acc 0) (acc 1) (acc 2) (acc 3) (acc 4) (acc 5) program
  split at run
  · rename_i yes
    simp only [ite_eq_left yes]
    exact useKey (d.start.readU64 (acc 5 + (ABI.accDataOffset + 40))) hp hr hk
      (SvmPeel.bind_rawLoadU64_ok run)
  · rename_i no
    simp only [ite_eq_right no]
    have after := SvmPeel.bind_rawLoadU32_ok run
    obtain ⟨arg, u, fromPure, done⟩ := (bind_ok_iff ..).mp after
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp fromPure
    exact useKey (d.start.readU32 (acc 2 + (ABI.accDataOffset + 8))).toUInt64 hp hr hk
      done

end DecisionGov.Promises
