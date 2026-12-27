import DecisionGov.MetaWire

/-! Mirror the host fixtures of genesis_reference.rs against the original
    Genesis Vote layouts. Compare fields, canonical bytes and rejection. -/
set_option autoImplicit false
open DecisionGov.MetaWire

private def values : List Nat :=
  [0, 1, 2, 7, 2^63, 2^64-3, 2^64-2, 2^64-1]

private def opt {α : Type} [ToString α] (x : Option α) : String :=
  (x.map toString).getD "-"

private def bytes (d : ByteArray) := String.intercalate "," (d.data.toList.map toString)
private def seeds (parts : List ByteArray) := String.intercalate "/" (parts.map bytes)
private def key (n : Nat) := ByteArray.mk (Array.replicate 32 n.toUInt8)
private def pattern (mark : String) (n : Nat) :=
  mark.toUTF8 ++ ByteArray.mk (((List.range n).drop 8).map (fun i => (i * 37 + 19).toUInt8)).toArray
private def flipByte (d : ByteArray) (i : Nat) := d.set! i (d[i]! ^^^ 1)

private def schedule (d : ByteArray) : IO Unit := do
  let v := (readBootstrapSchedule d).map fun (delay,start) => s!"{delay},{start}"
  IO.println s!"schedule {opt v}"

private def seedSchedules : IO Unit := do
  for delay in values do
    for start in values do
      let m := key delay
      let p := key start
      let parts := [governanceSeeds m p delay.toUInt64 start.toUInt64, ballotSeeds m p,
                    subPositionSeeds m p, proposalSeeds m p]
      IO.println s!"seeds {String.intercalate " " (parts.map seeds)}"
      schedule (le delay 8 ++ le start 8)
  let extra := pattern "schedule" 17
  for n in [:18] do schedule (extra.extract 0 n)

private def codec (k : Layout) (d : ByteArray) : IO Unit := do
  let label := s!"codec {size k} {d.size}"
  let some fields := deserialize k d | IO.println s!"{label} -"
  let some encoded := serialize k fields | throw (IO.userError s!"{label} failed to re-encode")
  let count := if k == .vote then 6 else 2
  let keys := (fields.take count).map fun x => bytes (le x 32)
  let others := (fields.drop count).map toString
  let ballot := if k == .ballot then [opt (hasLiveBallot d)] else []
  IO.println s!"{label} {String.intercalate " " (keys ++ others ++ ballot)} {bytes encoded}"

private def config := ((pattern "GVCONFG1" 264).set! 257 0).set! 258 0

private def codecs : IO Unit := do
  let p := (pattern "GVPROPV1" 112).set! 96 1
  let b := pattern "GVBALOT1" 120
  for (k, raw) in [(Layout.vote, config), (.ballot, b), (.proposal, p)] do
    let d := raw.push 255
    for n in [:d.size+1] do codec k (d.extract 0 n)
    for i in [:8] do codec k (flipByte d i)
  for flag in [:256] do
    codec .proposal (p.set! 96 flag.toUInt8)
    for other in [0,1,2,255] do
      codec .vote ((config.set! 257 flag.toUInt8).set! 258 other)
  let empty := b.extract 0 40 ++ le 0 32 ++ b.extract 72 b.size
  for i in [:33] do
    codec .ballot (if i < 32 then empty.set! (40+i) 1 else empty)

private def refund (pool cfg : ByteArray) : IO Unit :=
  IO.println s!"refund {opt (terminalRefundStartSlot pool cfg)}"

private def voteData (start delay : Nat) :=
  config.extract 0 233 ++ le (start+delay) 8 ++ le delay 8 ++ le start 8 ++ config.extract 257 264

private def poolData (start delay window : Nat) :=
  let p := pattern "SUBPOOL1" 273
  p.extract 0 240 ++ le (start+window) 8 ++ le window 8 ++ le start 8 ++ le delay 8 ++ p.extract 272 273

private def readers : IO Unit := do
  let pos := pattern "SUBPOS01" 98
  let position := fun d => IO.println s!"principal {opt (readSubPosition d (pos.extract 8 40) (pos.extract 40 72))}"
  for n in [:pos.size+1] do position (pos.extract 0 n)
  for i in [:80] do position (flipByte pos i)
  for start in values do
    for delay in values do
      let cfg := voteData start delay
      for window in values do refund (poolData start delay window) cfg
  let cfg := voteData 100 27
  let pool := poolData 100 27 10
  let inspect := fun d => do
    IO.println s!"outstanding {opt (readSubPoolOutstanding d)}"
    refund d cfg
  for n in [:pool.size+1] do inspect (pool.extract 0 n)
  for i in [:8] do inspect (flipByte pool i)
  for i in [80:88] do inspect (flipByte pool i)
  for i in [240:272] do inspect (flipByte pool i)
  for i in [233:259] do refund pool (flipByte cfg i)

def main : IO Unit := do
  seedSchedules
  codecs
  readers
