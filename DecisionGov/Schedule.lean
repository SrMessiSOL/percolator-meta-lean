import Init
import DecisionGov.Wire

/-!
Pure model of ApplyWeight (op 12) in aeyakovenko/percolator-lean at
8504f03c9fceba94c1f2bf6dcb0d2b74b3236329. See the ApplyWeight and OpenPool
files under Percolator/Incentives/Impl.

Inputs represent a checked config/target pair and a decoded proposal. The
caller checks accounts (owner, lamports, target's config), authorization,
and creation of the unique applied-proposal marker. A successful result
here is only the projected config and target update.
-/

set_option autoImplicit false

namespace DecisionGov.Schedule

structure State where
  realm : ByteArray
  targetKey : ByteArray
  genesisSlot : Nat
  epochLenSlots : Nat
  activationDelayEpochs : Nat
  activeWeight : Nat
  pendingWeight : Nat
  pendingActivateEpoch : Nat
  pendingPropId : Nat
  weightReserve : Nat
  deriving BEq, Inhabited

def maxU64 : Nat := 2^64 - 1

/-- Epoch zero is the sentinel for no planned change. -/
def inEffect (active pending activate epoch : Nat) : Nat :=
  if activate ≠ 0 ∧ activate ≤ epoch then pending else active

/-- A pending reduction still reserves the old weight. -/
def taken (active pending activate : Nat) : Nat :=
  if activate ≠ 0 ∧ active < pending then pending else active

def epochAt (s : State) (slot : Nat) : Nat :=
  (slot - s.genesisSlot) / s.epochLenSlots

/-- Exclusive application deadline, also the close slot of the replay marker. -/
def deadline (s : State) (p : Wire.GovProposal) : Nat :=
  p.votingEndSlot.toNat + (s.activationDelayEpochs + 2) * s.epochLenSlots

private def inputsFit (s : State) (slot : Nat) : Bool :=
  s.realm.size == 32 && s.targetKey.size == 32 &&
    [slot, s.genesisSlot, s.epochLenSlots, s.activationDelayEpochs, s.activeWeight,
     s.pendingWeight, s.pendingActivateEpoch, s.pendingPropId, s.weightReserve].all
      (fun n => decide (n ≤ maxU64))

private def matchesProposal (s : State) (p : Wire.GovProposal) : Bool :=
  p.realm == s.realm && p.passed == 1 && p.actionKind == 1 &&
    p.targetKey == s.targetKey && decide (s.pendingPropId ≤ p.proposalId.toNat)

private def oldTaken (s : State) : Nat :=
  taken s.activeWeight s.pendingWeight s.pendingActivateEpoch

private def updated (s : State) (slot : Nat) (p : Wire.GovProposal) : State :=
  let now := epochAt s slot
  let activate := now + s.activationDelayEpochs
  let effective := inEffect s.activeWeight s.pendingWeight s.pendingActivateEpoch now
  let free := s.weightReserve - oldTaken s
  { s with
    activeWeight := effective
    pendingWeight := p.newValue.toNat
    pendingActivateEpoch := activate
    pendingPropId := p.proposalId.toNat
    weightReserve := free + taken effective p.newValue.toNat activate }

/-- Use natural numbers and reject inputs and intermediate results outside u64.
The last addition is bounded by the 10,000 bps cap. -/
def applyWeight (s : State) (slot : Nat) (p : Wire.GovProposal) : Option State :=
  if inputsFit s slot = true ∧ matchesProposal s p = true ∧
      0 < s.activationDelayEpochs ∧ 0 < s.epochLenSlots ∧ s.genesisSlot ≤ slot ∧
      s.activationDelayEpochs + 2 ≤ maxU64 ∧
      (s.activationDelayEpochs + 2) * s.epochLenSlots ≤ maxU64 ∧
      deadline s p ≤ maxU64 ∧ slot < deadline s p ∧
      epochAt s slot + s.activationDelayEpochs ≤ maxU64 ∧
      p.newValue.toNat ≤ 10000 ∧ oldTaken s ≤ s.weightReserve ∧
      (updated s slot p).weightReserve ≤ 10000 then
    some (updated s slot p)
  else none

theorem acceptedSchedule {s next : State} {slot : Nat} {p : Wire.GovProposal}
    (h : applyWeight s slot p = some next) :
    slot < deadline s p ∧
    epochAt s slot < next.pendingActivateEpoch ∧
    next.pendingWeight = p.newValue.toNat ∧
    next.pendingPropId = p.proposalId.toNat ∧
    next.weightReserve ≤ 10000 := by
  unfold applyWeight at h
  split at h
  · rename_i checks
    obtain ⟨_, _, delay, _, _, _, _, _, before, _, _, _, cap⟩ := checks
    cases Option.some.inj h
    exact ⟨before, Nat.lt_add_of_pos_right delay, rfl, rfl, cap⟩
  · contradiction

theorem expired (s : State) (slot : Nat) (p : Wire.GovProposal)
    (late : deadline s p ≤ slot) : applyWeight s slot p = none := by
  unfold applyWeight
  split
  · rename_i checks
    obtain ⟨_, _, _, _, _, _, _, _, before, _⟩ := checks
    exact False.elim ((Nat.not_lt_of_ge late) before)
  · rfl

/- Fixed slots, distinct keys and an existing scheduled increase. -/
private def initial : State :=
  ⟨Wire.zeroKey, Wire.zeroKey.set! 0 1, 100, 10, 2, 200, 350, 4, 6, 9500⟩

private def proposal : Wire.GovProposal :=
  ⟨1, 1, 0, initial.realm, 7, initial.targetKey, Wire.zeroKey, 150, 130, 0, 0⟩

-- The previous increase takes effect exactly at epoch 4. The new decrease
-- holds the effective weight until its own activation.
#guard applyWeight initial 139 proposal == some
  { initial with
    pendingWeight := 150
    pendingActivateEpoch := 5
    pendingPropId := 7
    weightReserve := 9350 }
#guard applyWeight initial 140 proposal == some
  { initial with
    activeWeight := 350
    pendingWeight := 150
    pendingActivateEpoch := 6
    pendingPropId := 7 }
#guard (applyWeight initial 169 proposal).isSome
#guard (applyWeight initial 170 proposal).isNone
#guard (applyWeight initial 99 proposal).isNone
#guard (applyWeight initial 140 { proposal with newValue := 850 }).isSome
#guard (applyWeight initial 140 { proposal with newValue := 851 }).isNone
#guard (applyWeight initial 140 { proposal with newValue := 10001 }).isNone
#guard (applyWeight initial 140 { proposal with passed := 2 }).isNone
#guard (applyWeight initial 140 { proposal with actionKind := 2 }).isNone
#guard (applyWeight initial 140 { proposal with realm := initial.targetKey }).isNone
#guard (applyWeight initial 140 { proposal with targetKey := initial.realm }).isNone
#guard (applyWeight initial 140 { proposal with proposalId := 5 }).isNone
-- Equality is allowed here. Actual replay protection uses the separate marker.
#guard (applyWeight initial 140 { proposal with proposalId := 6 }).isSome
#guard (applyWeight { initial with weightReserve := 349 } 140 proposal).isNone
#guard (applyWeight { initial with epochLenSlots := 0 } 140 proposal).isNone
#guard (applyWeight { initial with activationDelayEpochs := 0 } 140 proposal).isNone
#guard (applyWeight { initial with activationDelayEpochs := maxU64 } 140 proposal).isNone
#guard (applyWeight { initial with epochLenSlots := maxU64 } 140 proposal).isNone
#guard (applyWeight initial 140 { proposal with votingEndSlot := UInt64.ofNat maxU64 }).isNone
#guard (applyWeight { initial with pendingWeight := maxU64 + 1 } 140 proposal).isNone
#guard inEffect 200 350 0 10 == 200
#guard taken 200 350 0 == 200

end DecisionGov.Schedule
