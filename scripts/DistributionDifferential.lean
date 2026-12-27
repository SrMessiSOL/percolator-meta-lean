import DecisionGov.MetaWire

/-! Match each decoded field and every byte of the serialized fixed-size region.
    Distribution entries follow the header and are outside these two codecs. -/
set_option autoImplicit false
open DecisionGov.MetaWire

private def bytes (d : ByteArray) := String.intercalate "," (d.data.toList.map toString)
private def parts (d : List ByteArray) := String.intercalate "/" (d.map bytes)
private def fill (n : Nat) (a : UInt8) := ByteArray.mk (Array.replicate n a)
private def pattern (n : Nat) :=
  ByteArray.mk ((List.range n).map (fun i => (i * 113 + 7).toUInt8)).toArray
private def key (v : Nat) := bytes (le v 32)

private def config (d : ByteArray) : String := Id.run do
  let some fields := deserialize .distribution d | return "-"
  let [mint, vault, authority, window, supply, proposal, slot, bump] := fields | return "-"
  let some sealed := isSealed d | return "-"
  let some encoded := serialize .distribution fields | return "-"
  return String.intercalate " " [key mint, key vault, key authority, toString window, toString supply,
    key proposal, toString slot, toString bump, toString sealed, bytes encoded]

private def header (d : ByteArray) : String := Id.run do
  let some fields := deserialize .header d | return "-"
  let [cfg, id, creator, capacity, count, total, sealed] := fields | return "-"
  let some encoded := serialize .header fields | return "-"
  return String.intercalate " " [key cfg, toString id, key creator, toString capacity, toString count,
    toString total, toString sealed, bytes encoded]

private def taken (d : ByteArray) (value : Option (Nat × ByteArray)) : String :=
  match value with
  | none => s!"-:{bytes d}"
  | some (x, rest) => s!"{x}:{bytes rest}"

def main : IO Unit := do
  let c := "DISTCFG1".toUTF8 ++ (pattern 172).extract 8 172
  let h := ("DISTPRP1".toUTF8 ++ (pattern 144).extract 8 144).set! 96 0
  for n in [:c.size+1] do
    IO.println s!"config {n} {config (c.extract 0 n)}"
  for n in [:h.size+1] do
    IO.println s!"header {n} {header (h.extract 0 n)}"
  for off in [:8] do
    let flip := fun (d : ByteArray) => d.set! off (d[off]! ^^^ 1)
    IO.println s!"tag {off} {config (flip c)} {header (flip h)}"
  for flag in [:256] do
    IO.println s!"sealed {flag} {header (h.set! 96 flag.toUInt8)}"
  let c := c.extract 0 120 ++ fill 32 0 ++ c.extract 152 c.size
  IO.println s!"empty {config c}"
  for off in [120:152] do
    IO.println s!"nonzero {off} {config (c.set! off 1)}"
  for v in [0,1,127,255] do
    let c := "DISTCFG1".toUTF8 ++ fill 160 v
    let h := ("DISTPRP1".toUTF8 ++ fill 96 v).set! 96 (v % 2)
    IO.println s!"fields {v} {config c} {header h}"
    let mint := fill 32 v
    let authority := fill 32 (v ^^^ 85)
    for id in [0,1,1000000,2^32,2^63,2^64-1].map UInt64.ofNat do
      let cfg := parts (distributionSeeds mint authority id)
      IO.println s!"seeds {v} {id} {cfg} {parts (distributionProposalSeeds authority id)}"
  let data := pattern 24
  for n in [:data.size+1] do
    let d := data.extract 0 n
    IO.println s!"take {n} {taken d (takeU32 d)} {taken d (takeU64 d)}"
