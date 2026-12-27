import DecisionGov.TwapWire

/-! Integer and slot accessors for the current Rust auction book.
    Only valid-width token amounts and in-bounds slices reach the Rust helpers.
    The Lean interface makes those preconditions explicit. -/
set_option autoImplicit false
namespace DecisionGov.BookWire
open TwapWire

def asU64 (n : Nat) : Option Nat := if n ≤ max64 then some n else none

def gcdU64 (a b : UInt64) : Option Nat := do
  guard (a != 0 && b != 0)
  return Nat.gcd a.toNat b.toNat

def slotOff (i : Nat) := current.slotOff i
def bookRdU64 (d : ByteArray) (o : Nat) := MetaWire.word d o 8
def bookRdU128 (d : ByteArray) (o : Nat) := MetaWire.word d o 16

def bookRdKey (d : ByteArray) (o : Nat) : Option ByteArray := do
  guard (o + 32 ≤ d.size)
  return d.extract o (o+32)

def bookWrU128 (d : ByteArray) (o v : Nat) : Option ByteArray := do
  guard (o + 16 ≤ d.size ∧ v ≤ max128)
  return d.extract 0 o ++ MetaWire.le v 16 ++ d.extract (o+16) d.size

theorem slot_in_book {i : Nat} (hi : i < maxBids) :
    slotOff i + current.slotSize ≤ current.size := by
  simp [slotOff, BookLayout.slotOff, current, BookLayout.size, maxBids] at *
  omega

end DecisionGov.BookWire
