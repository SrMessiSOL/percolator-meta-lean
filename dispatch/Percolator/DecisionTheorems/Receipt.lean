import Percolator.DecisionAudit.Addresses
import LeanSVM.Verify.DslPdaSeedTable
import LeanSVM.Verify.SvmPeel

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace DecisionGov.Promises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open Percolator.GovernanceModule DecisionGov.Adapter

private def table (s : SvmState) (w realm n : Ptr) : SvmState :=
  writeU64Table w 0 [w+120, 4, realm, 32, w+128, 8]
    ((s.writeU32 (w+120) 0x70727667).writeU64 (w+128) n)

private theorem table_spec (s : SvmState) (w realm n : Ptr) (lo : 0 < w.toNat)
    (hr : AboveReceiptBuffer w realm) :
    let t := table s w realm n
    decodeSignerSeedGroup t.mem w 3 =
      some ([103, 118, 114, 112] ++ s.readBytes realm 32 ++ u64ToLeBytes n) ∧
    ∀ a : Ptr, w.toNat + 136 ≤ a.toNat → t.mem a = s.mem a := by
  intro t
  let vs : List UInt64 := [w+120, 4, realm, 32, w+128, 8]
  let u := (s.writeU32 (w+120) 0x70727667).writeU64 (w+128) n
  have room : w.toNat + 136 ≤ 2^64 := by unfold AboveReceiptBuffer at hr; omega
  have tagOff : (w+120).toNat = w.toNat + 120 := u64_add_ofNat_toNat_noWrap (k := 120) (by omega)
  have nOff : (w+128).toNat = w.toNat + 128 := u64_add_ofNat_toNat_noWrap (k := 128) (by omega)
  have len : vs.length = 6 := rfl
  have hdr : ∀ i : Nat, ∀ h : i < vs.length,
      memReadU64 t.mem (w + UInt64.ofNat (8*i)) = vs[i] := by
    intro i h
    rw [memReadU64_eq_readU64]
    have e := writeU64Table_get w 0 vs u i h (by omega)
    rw [Nat.zero_add] at e
    exact e
  have out (a : Ptr) (ha : w.toNat + 48 ≤ a.toNat) : t.mem a = u.mem a :=
    writeU64Table_out w 0 vs u a (by omega) (Or.inr (by omega))
  have beyond (a : Ptr) (ha : w.toNat + 136 ≤ a.toNat) : t.mem a = s.mem a := by
    rw [out a (by omega)]
    unfold u
    rw [writeU64_out _ _ _ _ (by omega) (by omega), writeU32_out _ _ _ _ (by omega) (by omega)]
  refine ⟨?_, beyond⟩
  have tag : memReadBytes t.mem (w+120) 4 = [103,118,114,112] := by
    have lit : u32ToLeBytes 0x70727667 = [103,118,114,112] := by decide
    rw [← lit, ← memReadBytes_4_writeU32_same s (w+120) _ (by omega)]
    refine memReadBytes_congr _ fun i hi => ?_
    have := u64_add_ofNat_toNat_noWrap (a := w+120) (k := i) (by omega)
    rw [out _ (by omega)]
    exact writeU64_out _ _ _ _ (by omega) (by omega)
  have num : memReadBytes t.mem (w+128) 8 = u64ToLeBytes n := by
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64,
      readU64_congr (s₂ := u) (by omega) (fun a ha _ => out a (by omega))]
    exact congrArg u64ToLeBytes (SvmState.readU64_writeU64_same _ _ _)
  have dao : memReadBytes t.mem realm 32 = s.readBytes realm 32 := by
    rw [SvmState.readBytes_eq_memReadBytes]
    refine memReadBytes_congr _ fun i hi => ?_
    unfold AboveReceiptBuffer at hr
    have := u64_add_ofNat_toNat_noWrap (a := realm) (k := i) (by omega)
    exact beyond _ (by omega)
  have a0 : memReadU64 t.mem w = w+120 := by
    have h := hdr 0 (by omega)
    rwa [show (8*0 : Nat) = 0 from rfl, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
  have hz : (0 : UInt64).toNat = 0 := rfl
  have nz0 : w+120 ≠ 0 := ne_of_toNat_ne (by omega)
  have nz1 : realm ≠ 0 := ne_of_toNat_ne (by unfold AboveReceiptBuffer at hr; omega)
  have nz2 : w+128 ≠ 0 := ne_of_toNat_ne (by omega)
  simp only [decodeSignerSeedGroup, u64_add_assoc, show (16 : UInt64) + 8 = 24 from rfl,
    show (16 : UInt64) + 16 = 32 from rfl, show (32 : UInt64) + 8 = 40 from rfl,
    a0, show memReadU64 t.mem (w+8) = 4 from hdr 1 (by omega),
    show memReadU64 t.mem (w+16) = realm from hdr 2 (by omega),
    show memReadU64 t.mem (w+24) = 32 from hdr 3 (by omega),
    show memReadU64 t.mem (w+32) = w+128 from hdr 4 (by omega),
    show memReadU64 t.mem (w+40) = 8 from hdr 5 (by omega),
    show (4 : UInt64).toNat = 4 from rfl, show (8 : UInt64).toNat = 8 from rfl,
    show (32 : UInt64).toNat = 32 from rfl, tag, dao, num,
    show ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && w+120 == 0)) = false from by
      simp [MAX_PDA_SEED_LEN, nz0],
    show ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && realm == 0)) = false from by
      simp [MAX_PDA_SEED_LEN, nz1],
    show ((8 : UInt64) > MAX_PDA_SEED_LEN || ((8 : UInt64) != 0 && w+128 == 0)) = false from by
      simp [MAX_PDA_SEED_LEN, nz2],
    Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]

private theorem address_result {w count prog key : Ptr} {s t : SvmState}
    (lo : 0 < w.toNat) (aligned : w.toNat % 8 = 0) (size : count ≤ 5)
    (hp : AboveReceiptBuffer w prog) (hk : AboveReceiptBuffer w key)
    (found : tryFindProgramAddress w count prog (w+80) (w+112) s = .ok 0 t)
    (eq : readPubkey t (w+80) = readPubkey t key) :
    ∃ seeds bump, decodeSignerSeedGroup s.mem w count.toNat = some seeds ∧
      tryFindPda seeds (s.readBytes prog 32) = some (s.readBytes key 32, bump) ∧
      t.readU8 (w+112) = bump := by
  unfold AboveReceiptBuffer at hp hk
  have hz : (0 : UInt64).toNat = 0 := rfl
  have limit : count < MAX_PDA_SEEDS :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp size) (by decide))
  change sysTryFindProgramAddress w count prog (w+80) (w+112) s = .ok 0 t at found
  cases parsed : decodeSignerSeedGroup s.mem w count.toNat with
  | none =>
    unfold sysTryFindProgramAddress at found
    rw [parsed] at found
    split at found <;> cases found
  | some seeds =>
    have spec := (sysTryFindProgramAddress_spec w count prog (w+80) (w+112) s).2 seeds
      (ne_of_toNat_ne (by omega)) (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp limit)))
      (Or.inr ⟨ne_of_toNat_ne (by omega), aligned⟩) parsed
    have addr : (w+80).toNat = w.toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have bp : (w+112).toNat = w.toNat + 112 := u64_add_ofNat_toNat_noWrap (k := 112) (by omega)
    cases res : tryFindPda seeds (s.readBytes prog 32) with
    | none =>
      rw [spec.1 (Or.inr res)] at found
      cases found
    | some pair =>
      obtain ⟨digest, bump⟩ := pair
      obtain ⟨a, ok, bytes, bumpEq, _, frame⟩ := spec.2 digest bump limit
        (ne_of_toNat_ne (by omega)) (ne_of_toNat_ne (by omega)) (Or.inr (by omega)) res (by omega)
      cases found.symm.trans ok
      have unchanged : readPubkey t key = readPubkey s key := by
        apply readPubkey_congr hk.2
        exact fun x hx _ => frame x (Or.inr (by omega)) (ne_of_toNat_ne (by omega))
      refine ⟨seeds, bump, rfl, ?_, bumpEq⟩
      rw [res, ← bytes, SvmState.readBytes_eq_memReadBytes, SvmState.readBytes_eq_memReadBytes,
        memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, eq, unchanged]

theorem canonicalCheck : CanonicalCheck := by
  intro w count prog key s t lo aligned size hp hk run
  unfold requirePda at run
  obtain ⟨rc, after, found, checked⟩ := (bind_ok_iff ..).mp run
  obtain ⟨success, sameKey⟩ := SvmPeel.bind_require_ok checked
  rw [beq_iff_eq.mp success] at found
  obtain ⟨eq, rfl⟩ := (requireKeyEq_ok_iff (w+80) key Err.invalidAccountData after t).mp sameKey
  exact address_result lo aligned size hp hk found eq

private theorem checked_key (s t : SvmState) (w program realm n expected : Ptr)
    (run : receiptSeeds w program realm n expected s = .ok () t) :
    (n ≠ 0 ∧ n ≤ 0xffffffff) ∧ ∃ after,
      tryFindProgramAddress w 3 program (w+80) (w+112) (table s w realm n) = .ok 0 after ∧
      readPubkey after (w+80) = readPubkey after expected := by
  unfold receiptSeeds at run
  obtain ⟨range, run⟩ := SvmPeel.bind_require_ok run
  refine ⟨by simpa using range, ?_⟩
  have suffix : (do
      check ((← tryFindProgramAddress w 3 program (w+80) (w+112)) == 0)
      same (w+80) expected
      seed w 48 (w+112) 1
      seed w 64 w 4) (table s w realm n) = .ok () t := by
    simp only [seed, Bind.bind, SolanaM.bind, storeU32, rawStoreU32, storeU64, rawStoreU64] at run ⊢
    exact run
  obtain ⟨rc, after, found, afterFind⟩ := (bind_ok_iff ..).mp suffix
  obtain ⟨success, afterCheck⟩ := SvmPeel.bind_require_ok afterFind
  rw [beq_iff_eq.mp success] at found
  obtain ⟨_, _, eq, _⟩ := (bind_ok_iff ..).mp afterCheck
  exact ⟨after, found, ((requireKeyEq_ok_iff (w+80) expected Err.invalidAccountData after _).mp eq).1⟩

theorem receiptBound : ReceiptBound := by
  intro w prog realm n key s t lo aligned hp hr hk run
  obtain ⟨range, after, found, eq⟩ := checked_key s t w prog realm n key run
  obtain ⟨seeds, out⟩ := table_spec s w realm n lo hr
  obtain ⟨raw, bump, decoded, result, _⟩ := address_result lo aligned (by decide) hp hk found eq
  have seedEq := Option.some.inj (decoded.symm.trans seeds)
  have unchanged (p : Ptr) (fit : AboveReceiptBuffer w p) :
      (table s w realm n).readBytes p 32 = s.readBytes p 32 := by
    rw [SvmState.readBytes_eq_memReadBytes, SvmState.readBytes_eq_memReadBytes]
    apply memReadBytes_congr
    intro i hi
    unfold AboveReceiptBuffer at fit
    have := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
    exact out _ (by omega)
  rw [seedEq, unchanged prog hp, unchanged key hk] at result
  exact ⟨range, bump, result⟩

end DecisionGov.Promises
