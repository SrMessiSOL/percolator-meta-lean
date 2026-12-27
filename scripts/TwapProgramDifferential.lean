import DecisionGov.TwapWire

/-! Mirror twap_program_reference.rs on the five production book layouts, all
    config generations, both Squads encodings and integer auction fills. -/
set_option autoImplicit false
open DecisionGov DecisionGov.TwapWire

private def bytes (d : ByteArray) := String.intercalate "," (d.data.toList.map toString)
private def keys (d : List ByteArray) := String.intercalate "/" (d.map bytes)
private def nums (xs : List Nat) := String.intercalate "," (xs.map toString)
private def fill (n : Nat) (a : UInt8) := ByteArray.mk (Array.replicate n a)
private def pattern (n : Nat) :=
  ByteArray.mk ((List.range n).map (fun i => (i * 73 + 5).toUInt8)).toArray
private def patch (d : ByteArray) (i : Nat) (v : ByteArray) :=
  d.extract 0 i ++ v ++ d.extract (i+v.size) d.size
private def flipByte (d : ByteArray) (i : Nat) (n : UInt8) := d.set! i (d[i]! ^^^ n)

private def authorities : IO Unit := do
  for i in [0,1,127,255] do
    let k := fun j => fill 32 (i ^^^ j)
    IO.println s!"seeds {i} {keys (configSeeds (k 0) (k 1) (k 2) (k 3))} {keys (authoritySeeds (k 0))}"
  for collector in [0,1] do
    let member := if collector == 0 then 100 else 132
    let owner := fill 32 41
    let d := patch (pattern (member+38)) 0 Setup.TWAP.multisigDisc
    let d := (patch d 72 (MetaWire.le 1 2)).set! 94 collector
    let d := patch d (member-4) (MetaWire.le 1 4)
    let d := (patch d member owner).set! (member+32) 7
    let accepts := fun data => Setup.TWAP.validateMetadaoSquadsControl data owner
    for n in [:d.size+1] do
      IO.println s!"squads {collector} {n} {accepts (d.extract 0 n)}"
    for i in [:d.size] do
      IO.println s!"member {collector} {i} {accepts (flipByte d i 2)}"

private def serialized (c : Config) (n : Nat) :=
  ((c.serialize (fill n 165)).map bytes).getD "-"

private def config (d : ByteArray) : String := Id.run do
  let some c := Config.deserialize d | return "-"
  let ids := keys [c.coinMint, c.marketSlab, c.percolatorProgram, c.squadsMultisig,
    c.metadaoFutarchy, c.baseUnitSavingsAccount, c.custodyPool]
  let fields := nums [c.surplusBuyBurnBps, c.market0Domain.toNat, c.configBump.toNat,
    c.authorityBump.toNat, c.reservedFloor, c.baseUnitSavingsBps, c.buybackBps,
    c.custodyPrincipal, c.custodyMode.toNat, if c.rehandoffPending then 1 else 0,
    c.buybackRemainderBps, c.externalSurplusRemainderBps, c.auctionSplitRemainderBps]
  return s!"{ids} {fields} {serialized c d.size}"

private def configs : IO Unit := do
  let mut d := ((patch (pattern 277) 0 configDisc).set! 265 1).set! 266 1
  for off in [225,257,267] do d := patch d off (fill 5 0)
  let some c := Config.deserialize d | throw (IO.userError "invalid TWAP fixture")
  for n in [:d.size+1] do
    let raw := d.extract 0 n
    IO.println s!"size {n} {validateExitConfig raw} {config raw} {serialized c n}"
  for (n, offset) in [(200,0), (232,225), (264,257), (272,267), (277,267)] do
    let raw := d.extract 0 n
    let bad := flipByte raw 0 1
    IO.println s!"tag {n} {validateExitConfig bad} {config bad}"
    if n == 200 then continue
    for x in [0,1,9999,10000,12345678901,999999999999,1000000000000,2^40-1] do
      let data := patch raw offset (MetaWire.le x 5)
      IO.println s!"packed {n} {x} {validateExitConfig data} {config data}"
    for (a,b,t) in [(9999,9999,9999), (10000,0,0), (0,10000,0), (0,0,10000)] do
      let updated := { c with
        buybackRemainderBps := a, externalSurplusRemainderBps := b, auctionSplitRemainderBps := t }
      IO.println s!"digits {n} {a} {b} {t} {serialized updated n}"
  for mode in [0,1,2,3,255] do
    for pending in [0,1,2,255] do
      let raw := (d.set! 265 mode).set! 266 pending
      IO.println s!"mode {mode} {pending} {config raw}"

private def header (h : BookHeader) : String :=
  let ids := keys [h.config, h.coinMint, h.collateralMint, h.coinEscrow, h.settlementUsd, h.coinSink, h.holding]
  let fields := nums [h.reserveNum,h.reserveDen,h.roundLength,h.roundEnd,h.bidFee,h.sinkCutoffSlot,
    h.state.toNat,h.sinkMode.toNat,h.bookBump.toNat,h.escrowBump.toNat]
  s!"{ids} {fields}"

private def books : IO Unit := do
  let raw := patch (pattern (current.size+1)) 0 bookDisc
  for layout in [current,preCutoff,legacyBidFee,legacyHolding,initial] do
    let n := layout.size
    for i in [:maxBids] do
      IO.println s!"layout {n} {i} {layout.slotOff i} {layout.hasCancelClock}"
    for (size,valid) in [(n-1,true),(n,true),(n+1,true),(n,false)] do
      let d := (if valid then raw else flipByte raw 0 1).extract 0 size
      let direct := ((decodeBookHeader d layout).map header).getD "-"
      let active := ((loadBookHeader d).map header).getD "-"
      let exit := (loadExitBookHeader d).map fun (h,l) => s!"{l.size} {header h}"
      IO.println s!"book {size} {valid} {direct} {active} {exit.getD "-"}"

private def pair : Option Auction.Pair → String
  | none => "none"
  | some (x,y) => s!"{x},{y}"
private def result (p : Option (Option Auction.Pair)) := (p.map pair).getD "-"

private def auction : IO Unit := do
  let pairs := [none, some (0,0), some (1,2), some (2,1), some (2,2), some (max128,max128)]
  for p in pairs do
    for q in pairs do
      IO.println s!"best {pair p} {pair q} {pair (Auction.considerLargerPair p q)}"
  let rates := [(0,1), (1,0), (1,1), (1,2), (1,3), (2,3), (3,2), (3,4), (5,7), (3,5), (6,8), (9,7),
    (22,7), (355,113), (987,1597), (12200160415121876738,7540113804746346429),
    (max64,max64-1), (max64-1,max64), (max64,1), (1,max64)]
  for (a,b) in rates do
    for (c,d) in rates do
      let f := (Auction.simplestIntervalFraction a b c d).map fun v =>
        s!"{v.num},{v.den} {pair v.leftParent} {pair v.rightParent}"
      IO.println s!"fraction {a} {b} {c} {d} {f.getD "-"}"
      if a == 0 || b == 0 || c == 0 || d == 0 then continue
      for budget in [0,1,2,3,8,9,113,1597,max64,max128] do
        let nominal := Auction.executableIntegerPair budget a b c d
        let largest := Auction.maxExecutableIntegerPair budget a b c d
        IO.println s!"pair {a} {b} {c} {d} {budget} {result nominal} {result largest}"

def main : IO Unit := do
  authorities
  configs
  books
  auction
