import DecisionGov.Setup

/-! Compare whole setup plans, including account order, privileges and instruction bytes. -/
set_option autoImplicit false
open DecisionGov.Setup

private def bytes (d : ByteArray) := String.intercalate "," (d.data.toList.map toString)

private def dump (ixs : Array Instruction) : String :=
  String.intercalate ";" (ixs.toList.map fun ix =>
    let accounts := String.intercalate "/" (ix.accounts.toList.map fun m =>
      s!"{bytes m.key}:{m.signer}:{m.writable}")
    s!"{bytes ix.program}|{accounts}|{bytes ix.data}")

def main : IO Unit := do
  IO.println ((defaultRawSupply.map toString).getD "-")
  for base in [1, 95, 233] do
    let key := fun (i : Nat) => ByteArray.mk <|
      Array.ofFn fun j : Fin 32 => UInt8.ofNat (base + 3 * i + 7 * j.val)
    let a := key 0
    let b := key 1
    let c := key 2
    let d := key 3
    let e := key 4
    IO.println (((defaultInitCoinIxs a b c d e).map dump).getD "-")
    for decimals in [0, 6, 9, 18, 19, 20, 255] do
      let cap : UInt64 := 18446744073709551615
      for coins in [0, 1, 42_000_000, cap / 1_000_000, cap / 1_000_000 + 1, cap] do
        IO.println (((initFixedSupplyCoinIxs a b c d e decimals coins).map dump).getD "-")
