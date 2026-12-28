import Percolator.DecisionTheorems.Authentication
import Percolator.DecisionTheorems.Receipt
import Percolator.DecisionHandlers
import LeanSVM.Verify.CryptoPda

/-! The transaction-level proof obtains the address used by history from
    the serialized account bytes seen by the actual authentication guard. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace DecisionGov.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.GovernanceModule DecisionGov.Promises

/-- The default value is unreachable for a successful publication. -/
private def decodeAddress : Option (List UInt8 × UInt8) → Pubkey
  | some (key, _) => bytesToPubkey key
  | none => ⟨0, 0, 0, 0⟩

private theorem foundAddress {result : Option (List UInt8 × UInt8)} {key : Pubkey} {bump : UInt8}
    (found : result = some (pubkeyToBytes key, bump)) :
    key = decodeAddress result := by
  subst result
  exact (bytesToPubkey_pubkeyToBytes key).symm

def canonicalAddress (gov : Pubkey) : Address := fun dao number =>
  decodeAddress (tryFindPda ([103, 118, 114, 112] ++ pubkeyToBytes dao ++ u64ToLeBytes number)
    (pubkeyToBytes gov))

private theorem fullSlots {op : UInt8} (d : Attempt dispatch op 0) {t : SvmState}
    (auth : authenticate ACC_MEM_LO d.start = .ok () t) (six : 6 ≤ d.metas.length) :
    ∀ i : Fin 6, (HandlerContract.canonical d.fits d.pid).nonDup (prefixIndex 6 six i) = true := by
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have valid := validSerializedInput_of_mem_eq same
    (serializeTx_valid_input_of_bounds d.c d.metas d.sg d.ix d.pid d.fits)
  unfold authenticate at auth
  obtain ⟨⟨v,e,f,a,tx,p,ix,prog⟩, u, parsed, run⟩ := (bind_ok_iff ..).mp auth
  obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := valid.parse6_ok parsed
  dsimp only at run
  obtain ⟨_, hv, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, he, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, hf, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, ha, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, ht, run⟩ := SvmPeel.bind_pureM_ok run
  obtain ⟨_, hp, _⟩ := SvmPeel.bind_pureM_ok run
  intro i
  change (!((txAccSpecs d.c d.metas d.sg)[i.val]'(by rw [txAccSpecs_length]; omega)).isDup) = true
  rw [Bool.not_eq_true']
  apply nonDup_of_marker_on_validInput valid
  rcases show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 by omega with
    h | h | h | h | h | h <;> rw [h]
  · exact ((AccountView.requireNonDup_ok_iff ..).mp hv).1
  · exact ((AccountView.requireNonDup_ok_iff ..).mp he).1
  · exact ((AccountView.requireNonDup_ok_iff ..).mp hf).1
  · exact ((AccountView.requireNonDup_ok_iff ..).mp ha).1
  · exact ((AccountView.requireNonDup_ok_iff ..).mp ht).1
  · exact ((AccountView.requireNonDup_ok_iff ..).mp hp).1

open Decision in
theorem checked_of_auth {op : UInt8} (d : Attempt dispatch op 0) {t : SvmState}
    (auth : authenticate ACC_MEM_LO d.start = .ok () t) :
    AddressChecked (canonicalAddress d.pid) d.pid d.c d.metas d.sg d.ix := by
  intro live x saw
  have publish : op ≠ VETO := d.opcode.2 ▸ live
  obtain ⟨six, len, _, _, _, _, bump, found⟩ := authenticationAddress receiptBound op d t auth
  let b := HandlerContract.canonical d.fits d.pid
  let idx := prefixIndex 6 six
  let y := Query.inputs d.c d.metas d.sg d.ix d.pid idx
  have mem : d.start.mem = b.sPre.mem := rfl
  have dec := Query.decodeSlots b idx (fullSlots d auth six) (MemStackOr.of_mem_eq mem) (Nat.zero_le _)
  have size : UInt64.ofNat (y.acct market).data.size = 354 :=
    ((SvmStep.ok.inj (dec.size market)).1.symm.trans len)
  have fits : Query.Fits y market 117 32 := by
    unfold Query.Fits
    rw [size]
    decide
  have tag : Query.Fits y market 8 4 := by
    unfold Query.Fits
    rw [size]
    decide
  have program : readPubkey d.start b.progIdPtr = d.pid := dec.key .program trivial
  have key : readPubkey d.start (AccountView.keyPtr (b.slotPtr 5)) = y.key receipt :=
    dec.key (.account receipt) trivial
  have dao : readPubkey d.start (AccountView.dataPtr (b.slotPtr 2) + 117) =
      byteArrayReadPubkey (y.acct market).data 117 := dec.key (.field market 117) fits
  have num : d.start.readU32 (b.slotPtr 2 + (ABI.accDataOffset + 8)) =
      byteArrayReadU32 (y.acct market).data 8 := by
    rw [← UInt64.add_assoc]
    exact (SvmStep.ok.inj (dec.tag market 8 tag)).1
  have read (p : Ptr) : d.start.readBytes p 32 = pubkeyToBytes (readPubkey d.start p) := by
    rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_32_eq_pubkeyToBytes]
  simp only [beq_iff_eq, ite_eq_right publish] at found
  change tryFindPda ([103, 118, 114, 112] ++ d.start.readBytes (AccountView.dataPtr (b.slotPtr 2) + 117) 32 ++
    u64ToLeBytes (d.start.readU32 (b.slotPtr 2 + (ABI.accDataOffset + 8))).toUInt64)
    (d.start.readBytes b.progIdPtr 32) =
    some (d.start.readBytes (AccountView.keyPtr (b.slotPtr 5)) 32, bump) at found
  rw [read, read, read, program, key, dao, num] at found
  have seen : Saw y d.c d.metas d.sg d.ix d.pid := Saw.of_inputs six
  have eq : x.key = y.key := by
    funext i
    have keys := saw.keys.symm.trans seen.keys
    have atI := congrArg (fun l : List Pubkey => l[i.val]?) keys
    simpa only [List.getElem?_ofFn, dite_eq_left i.isLt, Option.some.injEq] using atI
  unfold MarketKey
  rw [eq, ← seen.acct market]
  exact foundAddress found

end DecisionGov.History
