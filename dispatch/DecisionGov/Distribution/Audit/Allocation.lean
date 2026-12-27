import DecisionGov.Distribution.Impl.Allocation

/-! What the allocation handlers promise once the account specs and
    instruction decoding have succeeded. These predicates describe the
    actual handler computations and field lists. No assumption about a
    total allocation is implicit in the authority's power to seal. -/
set_option autoImplicit false
namespace DecisionGov.Distribution.Audit
open LeanSVM LeanSVM.Verify
open Allocation

/-- Each successful decision is bound to this configuration and its signer. -/
def SignedFor (x : Query.Inputs (Fin count)) (authority : Pubkey) : Prop :=
  x.signer actor ∧ x.key actor = authority ∧
  byteArrayReadPubkey (x.acct proposal).data 8 = x.key cfg ∧
  byteArrayReadPubkey (x.acct cfg).data 120 = Pubkey.zero

/-- Rust accepts a nonempty partial proposal at this boundary. Genesis
    Vote checks full allocation separately at registration. -/
def MaySeal (d : Candidate) : Prop :=
  d.authorized = true ∧ d.bound = true ∧ d.decided = false ∧
  d.entries.toNat > 0 ∧ d.amount.toNat ≤ d.supply.toNat

def SealOnlyIfAndWorks : Prop := ∀ (d : Candidate) (slot : UInt64),
  ((sealHandler slot).compute d slot).eval = .ok () ↔ MaySeal d

/-- Install exactly this winner and slot, preserve the configuration
    bump, mark the proposal, and normalize the reserved bytes. -/
def SealEffect : Prop := ∀ (d : Candidate) (slot : UInt64),
  (sealHandler slot).fields 0 d slot () =
    Writes.put 120 d.winner.w0 (Writes.put 128 d.winner.w1 (Writes.put 136 d.winner.w2
      (Writes.put 144 d.winner.w3 (Writes.put 152 slot (Writes.put 160 d.bump.toUInt64 Writes.nil))))) ∧
  (sealHandler slot).fields 1 d slot () = Writes.put 96 1 Writes.nil

/-- The current creator can extend an undecided allocation. The decoder
    sums a batch of nonzero amounts payable to nonzero public keys.
    An empty batch is permitted and preserves the old total. -/
def MayAppend (b : Batch) (d : Book) : Prop :=
  d.creator = true ∧ d.bound = true ∧ d.decided = false ∧ d.sealed = false ∧
  d.entries.toNat + b.count.toNat ≤ d.capacity.toNat ∧
  d.total.toNat + b.amount.toNat < 2^64 ∧
  (b.count = 0 ∨ d.total.toNat + b.amount.toNat ≤ d.supply.toNat)

def AppendOnlyIfAndWorks : Prop := ∀ (b : Batch) (d : Book) (slot : UInt64),
  (∃ next, ((appendHandler b).compute d slot).eval = .ok next) ↔ MayAppend b d

def AppendEffect : Prop := ∀ (b : Batch) (d : Book) (slot : UInt64) (next : Totals),
  ((appendHandler b).compute d slot).eval = .ok next →
  next.entries.toNat = d.entries.toNat + b.count.toNat ∧
  next.amount.toNat = d.total.toNat + b.amount.toNat

def AllocationPromises : Prop :=
  SealOnlyIfAndWorks ∧ SealEffect ∧ AppendOnlyIfAndWorks ∧ AppendEffect
end DecisionGov.Distribution.Audit
