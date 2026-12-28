import Percolator.DecisionAudit.Reservation
import Percolator.DecisionAudit.Receipt
import LeanSVM.Verify.DslPdaQuery
import LeanSVM.Verify.DslQuiet
import LeanSVM.Verify.DslCreateRecordRent
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.SvmPeel

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslCreateRecord Percolator.GovernanceModule
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.SvmPeel

private abbrev buf := STACK_MEM_HI - 136

/-- Scratch space for the address check cannot overlap the serialized transaction. -/
private def Scratch {α : Type} (m : SolanaM α) : Prop := ∀ s v t, m s = .ok v t →
  MemStackOr s t (fun _ => False) ∧ SameRecord s t ∧
    t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler

private theorem Scratch.then {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (a : Scratch m) (b : ∀ x, Scratch (f x)) : Scratch (m >>= f) := by
  intro s v t run
  obtain ⟨x, u, first, last⟩ := (bind_ok_iff ..).mp run
  obtain ⟨f1, q1, p1, h1⟩ := a s x u first
  obtain ⟨f2, q2, p2, h2⟩ := b x u v t last
  exact ⟨f1.trans_same f2, q1.trans q2, p2.trans p1, h2.trans h1⟩

private theorem scratchRead {α : Type} {m : SolanaM α} (h : PureM m) : Scratch m := by
  intro s v t run
  rw [h s v t run]
  exact ⟨.refl _ _, .refl _, rfl, rfl⟩

private theorem scratch64 (o v : UInt64) (lo : (buf + o).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    Scratch (storeU64 buf o v) := by
  intro s x t run
  have bound : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have mem := WritesWithin.storeU64 buf o v (by omega) s x t run
  refine ⟨.of_stack_writes _ (fun k hk => mem k fun h =>
    hk (Nat.lt_of_lt_of_le h.2 lo)), Quiet.storeU64 _ _ _ _ _ _ run, ?_⟩
  cases run
  exact ⟨rfl, rfl⟩

private theorem scratchSeed (o p l : UInt64)
    (a : (buf + o).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (b : (buf + (o+8)).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    Scratch (DecisionGov.Adapter.seed buf o p l) :=
  (scratch64 _ _ a).then fun _ => scratch64 _ _ b

private theorem scratchTag : Scratch (storeU32 buf 120 0x70727667) := by
  intro s x t run
  have mem := WritesWithin.storeU32 buf 120 0x70727667 (by decide) s x t run
  refine ⟨.of_stack_writes _ (fun k hk => mem k fun h =>
    hk (Nat.lt_of_lt_of_le h.2 (by decide))), Quiet.storeU32 _ _ _ _ _ _ run, ?_⟩
  cases run
  exact ⟨rfl, rfl⟩

private theorem scratchFind (pid : Ptr) :
    Scratch (tryFindProgramAddress buf 3 pid (buf+80) (buf+112)) := by
  intro s x t run
  have mem := WritesWithin.tryFindProgramAddress buf 3 pid (buf+80) (buf+112) (by decide) s x t run
  refine ⟨.of_stack_writes _ (fun k hk => mem k fun h => hk ?_), Quiet.tryFind _ _ _ _ _ _ _ _ run,
    tryFindProgramAddress_preservesStackSp _ _ _ _ _ _ _ _ run,
    (tryFindProgramAddress_preservesMeta _ _ _ _ _ _ _ _ run).2.2.2.2.2.2.2⟩
  rcases h with h | h <;> exact Nat.lt_of_lt_of_le h.2 (by decide)

private theorem seeds (pid realm number expected : Ptr) :
    Scratch (receiptSeeds buf pid realm number expected) := by
  unfold receiptSeeds DecisionGov.Adapter.check DecisionGov.Adapter.same
  refine (scratchRead (PureM.require _ _)).then fun _ => scratchTag.then fun _ =>
    (scratch64 _ _ (by decide)).then fun _ =>
    (scratchSeed _ _ _ (by decide) (by decide)).then fun _ =>
    (scratchSeed _ _ _ (by decide) (by decide)).then fun _ =>
    (scratchSeed _ _ _ (by decide) (by decide)).then fun _ =>
    (scratchFind _).then fun _ =>
    (scratchRead (PureM.require _ _)).then fun _ => ?_
  have eq (a b : Ptr) : Scratch (DecisionGov.Adapter.same a b) :=
    (scratchRead (PureM.pubkeyEq _ _)).then fun _ => scratchRead (PureM.require _ _)
  exact (eq _ _).then fun _ => (scratchSeed _ _ _ (by decide) (by decide)).then fun _ =>
    scratchSeed _ _ _ (by decide) (by decide)

private theorem rentQuiet : Quiet (rentMinimum 144 (by decide)) := by
  have rent (p : Ptr) : Quiet (getRent p) := by
    intro s v t run
    unfold getRent sysGetRent at run
    repeat' split at run
    all_goals
      cases run
      try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have read (p o : Ptr) : Quiet (loadU64 p o) := by
    intro s v t run
    cases run
    exact .refl _
  unfold rentMinimum
  refine Quiet.step (Quiet.stackAlloc _) fun p => Quiet.step (rent p) fun _ =>
    Quiet.step (Quiet.require _ _) fun _ => Quiet.step (read _ _) fun _ =>
    Quiet.step (read _ _) fun _ => Quiet.step (Quiet.require _ _) fun _ => ?_
  dsimp only
  split
  · exact Quiet.pure _
  · exact Quiet.step (Quiet.require _ _) fun _ => Quiet.pure _

private theorem canonical (bound : ReceiptBound) {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (T : Fin ms.length) (full : b.nonDup T = true) (len : ix.size = 41)
    {s t : SvmState} (mem : s.mem = b.sPre.mem)
    (run : receiptSeeds buf b.progIdPtr (b.ixSlice.ptr + 1)
      (s.readU64 (b.ixSlice.ptr + 33)) (AccountView.keyPtr (b.slotPtr T)) s = .ok () t) :
    let n := byteArrayReadU64 ix 33
    n ≠ 0 ∧ n ≤ 0xffffffff ∧
    ∃ bump, tryFindPda ([103, 118, 114, 112] ++ pubkeyToBytes (byteArrayReadPubkey ix 1) ++ u64ToLeBytes n)
      (pubkeyToBytes pid) = some (pubkeyToBytes (b.key T), bump) := by
  let idx : Unit → Fin ms.length := fun _ => T
  have high := DslPdaQuery.slotCursor_keyPtr_above b idx (fun _ => full)
  have dec := Query.decodeSlots b idx (fun _ => full) (MemStackOr.of_mem_eq mem) (l := 41) (by omega)
  have endBuf : buf.toNat + 136 = STACK_MEM_HI.toNat := by decide
  have program : AboveReceiptBuffer buf b.progIdPtr := by
    unfold AboveReceiptBuffer
    rw [endBuf]
    exact high .program trivial
  have target : AboveReceiptBuffer buf (AccountView.keyPtr (b.slotPtr T)) := by
    unfold AboveReceiptBuffer
    rw [endBuf]
    exact high (.account ()) trivial
  have realm : AboveReceiptBuffer buf (b.ixSlice.ptr + 1) := by
    have h := b.ixSpanValid
    unfold SpanValid WireAuto.CpiBufAuto.inAccMem at h
    rw [b.ixSlice_len_toNat, len] at h
    have one : (1 : UInt64).toNat = 1 := rfl
    have lo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    unfold AboveReceiptBuffer
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  obtain ⟨⟨nz, small⟩, bump, found⟩ := bound _ _ _ _ _ _ _ (by decide) (by decide)
    program realm target run
  have read (p : Ptr) : s.readBytes p 32 = pubkeyToBytes (readPubkey s p) := by
    rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_32_eq_pubkeyToBytes]
  have agree : AccMemUnchanged (serializeTx c ms sg ix pid) s b.ixSlice.ptr b.ixSlice.len :=
    fun x _ => (congrFun mem x).symm
  have key : readPubkey s (AccountView.keyPtr (b.slotPtr T)) = b.key T := dec.key (.account ()) trivial
  have prog : readPubkey s b.progIdPtr = pid := dec.key .program trivial
  have dao : readPubkey s (b.ixSlice.ptr + 1) = byteArrayReadPubkey ix 1 :=
    serializeTx_ix_readPubkey (progId := pid) b.hB agree (off := 1) (by omega)
  have num : s.readU64 (b.ixSlice.ptr + 33) = byteArrayReadU64 ix 33 :=
    serializeTx_ix_readU64 (progId := pid) b.hB agree (off := 33) (by omega)
  rw [read, read, read, dao, key, prog, num] at found
  rw [num] at nz small
  exact ⟨nz, small, bump, found⟩

private theorem noAlias {op : UInt8} (d : Attempt dispatch op 3)
    (h : d.metas.length = 3) (a : d.start.mem (accPtr ACC_MEM_LO (txAccSpecs d.c d.metas d.sg) 0) = ABI.nonDupMarker)
    (b : d.start.mem (accPtr ACC_MEM_LO (txAccSpecs d.c d.metas d.sg) 1) = ABI.nonDupMarker)
    (c : d.start.mem (accPtr ACC_MEM_LO (txAccSpecs d.c d.metas d.sg) 2) = ABI.nonDupMarker) :
    ∀ i : Fin d.metas.length, ((txAccSpecs d.c d.metas d.sg)[i.val]'(by
      rw [txAccSpecs_length]; exact i.isLt)).isDup = false := by
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have valid := validSerializedInput_of_mem_eq same
    (serializeTx_valid_input_of_bounds d.c d.metas d.sg d.ix d.pid d.fits)
  intro i
  apply nonDup_of_marker_on_validInput valid
  rcases show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega with v | v | v
  · rw [v]; exact a
  · rw [v]; exact b
  · rw [v]; exact c

theorem reservationEffect (bound : ReceiptBound) : Reservation := by
  intro op d three ok
  obtain ⟨post, ran, accepted⟩ := ok
  have result := d.result_of_run ran accepted
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have valid := validSerializedInput_of_mem_eq same
    (serializeTx_valid_input_of_bounds d.c d.metas d.sg d.ix d.pid d.fits)
  have size : 3 ≤ (txAccSpecs d.c d.metas d.sg).length := by
    rw [txAccSpecs_length, three]
    exact Nat.le_refl _
  have num : d.start.readU64 ACC_MEM_LO = 3 := by
    rw [valid.numAccsEq, txAccSpecs_length, three]
    rfl
  have run : reserveReceipt ACC_MEM_LO d.start = .ok () post := by
    unfold dispatch Input.numAccounts rawLoadU64 at ran
    simp only [Bind.bind, SolanaM.bind, beq_iff_eq] at ran
    split at ran
    · exact ran
    · rename_i wrong
      exact False.elim (wrong num)
  unfold reserveReceipt at run
  rw [CheckedDispatch.bind_ok (valid.parse3_valid size)] at run
  dsimp only at run
  obtain ⟨_, p, run⟩ := bind_pureM_ok run
  obtain ⟨_, t, run⟩ := bind_pureM_ok run
  obtain ⟨_, s, run⟩ := bind_pureM_ok run
  have nd := noAlias d three ((AccountView.requireNonDup_ok_iff ..).mp p).1
    ((AccountView.requireNonDup_ok_iff ..).mp t).1 ((AccountView.requireNonDup_ok_iff ..).mp s).1
  let b : TxSlotBundle d.c d.metas d.sg d.ix d.pid d.metas.length :=
    ⟨d.fits, Nat.le_refl _, fun _ => true, fun i _ => nd i⟩
  let P : Fin d.metas.length := ⟨0, by omega⟩
  let T : Fin d.metas.length := ⟨1, by omega⟩
  let S : Fin d.metas.length := ⟨2, by omega⟩
  obtain ⟨sign, run⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_isSigner_ok run)
  have signed : b.key P ∈ d.sg :=
    (b.slot_info (i := P) rfl).2.2.2.2.2.2.2.1.mp (bne_iff_ne.mp sign)
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  have lenEq : d.ix.size = 41 := by
    have small : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
    rw [← UInt64.toNat_ofNat_of_lt' small, beq_iff_eq.mp len]
    rfl
  have run := (SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok run)).2
  have run := (SvmPeel.bind_require_ok (SvmPeel.bind_loadU64_ok (SvmPeel.bind_loadU64_ok
    (SvmPeel.bind_loadU64_ok (SvmPeel.bind_loadU64_ok run))))).2
  obtain ⟨w, start, alloc, run⟩ := (bind_ok_iff ..).mp run
  have startEq : start = { d.start with stackSp := buf } := by cases alloc; rfl
  have wEq : w = buf := by cases alloc; rfl
  subst w start
  have run := SvmPeel.bind_loadU64_ok run
  obtain ⟨_, checked, check, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨nz, small, address⟩ := canonical bound b T rfl lenEq (s := { d.start with stackSp := buf }) rfl check
  obtain ⟨frame, clean, sp, hand⟩ := seeds _ _ _ _ _ _ _ check
  unfold allocateRentExempt at run
  obtain ⟨rent, ready, read, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨minimum, pos, sp', hand', frame'⟩ := rentMinimum_ok (by decide)
    (by rw [sp]; change 32 ≤ buf.toNat ∧ buf.toNat ≤ STACK_MEM_HI.toNat; decide)
    (by rw [sp]; change buf.toNat % 8 = 0; decide) read
  have clean' := clean.trans (rentQuiet _ _ _ read)
  have frozen : MemStackOr b.sPre ready (fun _ => False) := frame.trans_same frame'
  have cpi : ready.cpiHandler = d.cpi := hand'.trans hand
  have room : 480 < ready.stackSp.toNat ∧ ready.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [sp', sp]
    change 480 < buf.toNat - 24 ∧ buf.toNat - 24 ≤ STACK_MEM_HI.toNat
    decide
  have lens : ready.callerSlots = b.sPre.callerSlots := clean'.dataLens
  have created : createRecord (b.slotPtr S) (b.slotPtr P) (b.slotPtr T) b.progIdPtr rent 144
      (buf + 64) Writes.nil (by simp [Writes.nil]) ready = .ok () post := by
    unfold createRecord
    exact (bind_ok_iff ..).mpr ⟨(), post, run, rfl⟩
  obtain ⟨effect, _, paid, noOverflow, was, keys⟩ := createRecord_commit d.policy b
    (S := S) (P := P) (T := T) rfl rfl rfl frozen cpi room lens created
  have all := createRecord_commit_after d.policy b (S := S) (P := P) (T := T)
    rfl rfl rfl (dirty := []) (fun x hx => frozen x fun h => hx (h.imp id False.elim))
    cpi room lens created
  have calls : OnlySystemCalls ready post := all.2.2.2.2.2.2.1
  have quiet : ready.cpiCalls = [] := clean'.calls
  have sameRent : checked.rent = d.c.rent := clean.rent
  rw [sameRent] at minimum
  dsimp only
  unfold Attempt.calls Attempt.committed
  rw [result]
  refine ⟨nz, small, address, signed, keys.2.2.2, keys.1, was.1, was.2, ?_, rent, minimum, pos,
    paid, noOverflow, all.2.2.2.2.2.2.2.1, effect⟩
  intro call member
  exact (calls call member).resolve_left (by simp [quiet])

end DecisionGov.Promises
