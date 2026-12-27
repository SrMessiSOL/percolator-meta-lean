import DecisionGov.RewardWire

/-! Paired with reward_reference.rs. Decode identical bytes, project the observed
    values, and re-encode into independently initialized buffers. -/
set_option autoImplicit false
open DecisionGov DecisionGov.RewardWire

private def must {α : Type} (x : Option α) : IO α := do
  let some a := x | throw (IO.userError "unexpected rejection of valid reward fixture")
  return a

private def opt {α : Type} [ToString α] (x : Option α) : String :=
  (x.map toString).getD "-"

private def bytes (d : ByteArray) := String.intercalate "," (d.data.toList.map toString)
private def fill (n : Nat) (a : UInt8) := ByteArray.mk (Array.replicate n a)
private def pattern (n : Nat) :=
  ByteArray.mk ((List.range n).map (fun i => (i * 37 + 19).toUInt8)).toArray
private def key (n : Nat) := n * ((2^256 - 1) / 255)
private def keyBytes (k : Nat) := bytes (MetaWire.le k 32)
private def seeds (parts : List ByteArray) := String.intercalate "/" (parts.map bytes)
private def tag (d : ByteArray) (mark : String) := mark.toUTF8 ++ d.extract 8 d.size
private def groups : List Rewards.Cohort := [.insurance, .backing, .lp, .trader, .funding]

private def counters : IO Unit := do
  let values := [0, 1, 2, 3, 4, 2^64, 2^127, Rewards.max128-1, Rewards.max128]
  for a in values do
    for b in values do
      for c in values do
        let p : Rewards.Portfolio := ⟨a,b,c,0,0⟩
        let row := [opt (Rewards.replaceCohortPoints a b c), opt (Rewards.capResidualPoints a b c),
          toString (Rewards.residualCounter .lp p), toString (Rewards.residualCounter .trader p),
          toString (Rewards.fundingPayerCounter a b), toString (Rewards.capitalPoints a false),
          toString (Rewards.capitalPoints a true)]
        IO.println s!"points {a} {b} {c} {String.intercalate " " row}"

private def taken (d : ByteArray) (value : Option (Nat × ByteArray))
    (showValue : Nat → String := toString) : String :=
  match value with
  | none => s!"-:{bytes d}"
  | some (x, rest) => s!"{showValue x}:{bytes rest}"

private def readers : IO Unit := do
  let p := pattern 310
  for i in [:311] do
    let d := p.extract 0 i
    let f := (readPortfolioFundingFlow d).map fun (l,r,s,t) => s!"{l},{r},{s},{t}"
    let r := (readPortfolioResidual d).map fun (a,b,c) => s!"{a},{b},{c}"
    IO.println s!"portfolio {i} {opt (readU128 d 7)} {opt r} {opt f}"
  for i in [:41] do
    let d := p.extract 0 i
    IO.println s!"take {i} {taken d (takeU16 d)} {taken d (takeU64 d)} {taken d (takePubkey d) keyBytes}"
  for n in [0,1,127,255] do
    for (g, c) in groups.zipIdx do
      let family := groups.idxOf (Rewards.family g)
      let stake := stakeSeeds (key n) (key (n ^^^ 1)) (key (n ^^^ 2)) family.toUInt8
      IO.println s!"seeds {n} {c} {family} {seeds (configSeeds (key n))} {seeds stake}"
  for withdrawn in [0,1,2] do
    for terminal in [0,1,2] do
      for (principal, returned, slot) in [(0,0,0), (0,9,0), (0,7,1), (0,Rewards.max64,2^40-1),
          (17,5,6), (Rewards.max64,0,7)] do
        let d := tag (pattern 108) "SUBPOS01"
        let d := d.extract 0 72 ++ MetaWire.le principal 8 ++ MetaWire.le returned 8 ++
          MetaWire.le withdrawn 1 ++ d.extract 89 98 ++ MetaWire.le terminal 1 ++
          MetaWire.le slot 5 ++ d.extract 104 108
        for i in [0,79,88,89,96,97,98,99,103,104,108,107] do
          let s := (if i == 107 then d.set! 0 0 else d).extract 0 i
          let amt := (readSubledgerPrincipal s).map fun (a,b) => s!"{a},{b}"
          let snap := (readTerminalReturnSnapshot s).map fun v => match v with
            | none => "none"
            | some (a,b) => s!"{a},{opt b}"
          let id := s!"{i} {withdrawn} {terminal} {principal} {returned} {slot}"
          IO.println s!"position {id} {validateSubledgerPosition s} {opt amt} {opt snap} {opt (readSubledgerStartSlot s)}"

private def configs : IO Unit := do
  let d := (((tag (pattern 1453) "RDCONFG1").set! 466 3).set! 871 0).set! 872 1
  for i in [0,8,822,823,824,1448,1449,1453] do
    let result := (Config.deserialize (d.extract 0 i)).bind fun c => do
      let out ← c.serialize (fill i 165)
      let upgraded ← c.serialize
      return s!"{bytes out} {bytes upgraded}"
    IO.println s!"config {i} {opt result}"
  for (off, val) in [(0,0), (466,9), (466,10), (466,255), (871,1), (871,2), (872,0), (872,2)] do
    IO.println s!"config-field {off} {val} {(Config.deserialize (d.set! off val)).isSome}"
  let bad := (d.set! 871 1).set! 872 0
  IO.println s!"legacy-variable {(Config.deserialize bad).isSome}"
  let bad := bad.extract 0 823 ++ fill 32 0 ++ (bad.set! 872 1).extract 855 bad.size
  IO.println s!"zero-authority {(Config.deserialize bad).isSome}"
  let original ← must (Config.deserialize d)
  for count in [0,1,3,9] do
    let c := { original with
      marketGroup := key 1, subledgerPool := key 11, backingPool := key 21, extraMarketCount := count
      extraMarkets := ((List.range 9).map (fun i => key (i+2))).set 2 (key 0)
      extraInsurancePools := (List.range 9).map fun i => key (i+12)
      extraBackingPools := (List.range 9).map fun i => key (i+22) }
    for n in [:32] do
      let k := key n
      let allowed := s!"{c.marketAllowed k} {opt (c.marketIndex k)}"
      IO.println s!"allowed {count} {n} {allowed} {c.poolAllowed 0 k} {c.poolAllowed 1 k} {c.poolAllowed 2 k}"
    for i in [:10] do
      IO.println s!"market {count} {i} {opt ((c.marketAt i).map keyBytes)}"
  for (ins,backing,lp,funding) in [(0,0,0,0), (1,2,3333,111), (5000,1000,3000,1000),
      (10000,0,0,0), (5000,5000,5000,5000)] do
    let r : Rewards.Rules := ⟨0,1,1,0,ins,backing,lp,funding,0⟩
    for supply in [0,1,9999,10000,10001,Rewards.max64] do
      for (g,i) in groups.zipIdx do
        IO.println s!"supply {ins} {backing} {lp} {funding} {supply} {i} {Rewards.traderBps r} {Rewards.cohortSupply r supply g}"
  for i in [0,1,2,3,4,5,255] do
    let (prev, change) := original.cohortPointsMut i
    let c := change Rewards.max128
    let out ← must (c.serialize (fill d.size 165))
    IO.println s!"lens {i} {prev} {c.frozenCohortPoints i} {bytes out}"

private def stakes : IO Unit := do
  let d := tag (pattern 225) "RDSTAKE1"
  for i in [0,8,210,211,212,213,219,220,225,224] do
    let raw := d.extract 0 i
    let raw := match i with
      | 211 => raw.set! 210 0
      | 212 => raw.set! 210 1
      | 224 => raw.set! 0 0
      | _ => raw
    let result := (Stake.deserialize raw).bind fun s => do
      let out ← s.serialize (fill i 165)
      let upgraded ← s.serialize
      return s!"{keyBytes s.owner} {s.claimed} {s.portfolioMarketIndex} {s.portfolioId} {bytes out} {bytes upgraded}"
    IO.println s!"stake {i} {opt result}"
  for i in [0,1,8,39,193] do
    IO.println s!"pk {i} {opt ((pk d i).map keyBytes)}"

private def snapshot (s : Snapshot) : String :=
  let c := s.counters
  String.intercalate ":" [keyBytes s.marketGroup, keyBytes s.portfolio, keyBytes s.owner, toString s.portfolioId,
    toString c.crystallized, toString c.spent, toString c.received,
    toString c.fundingPaid.long, toString c.fundingReceived.long,
    toString c.fundingPaid.short, toString c.fundingReceived.short]

private def archives : IO Unit := do
  let d := tag (pattern 265) "RDARCH01"
  for i in [0,8,136,263,264,265] do
    let raw := d.extract 0 i
    IO.println s!"archive {i} {opt (((PortfolioArchive.deserialize raw).bind PortfolioArchive.serialize).map bytes)}"
  IO.println s!"archive-tag {(PortfolioArchive.deserialize ((d.set! 0 0).extract 0 264)).isSome}"
  let blank := PortfolioArchive.empty (key 1) (key 2) (key 3) (key 4)
  IO.println s!"blank {bytes (← must blank.serialize)}"
  for i in [:5] do
    let k := fun j => if i == j then key 42 else key j
    IO.println s!"identity {i} {blank.validateIdentity (k 1) (k 2) (k 3) (k 4)}"
  let live := fun id mode =>
    let k := fun j => if mode == j then key 9 else key (j+1)
    let n := fun j => if mode == j + 3 then Rewards.max128 else j
    (⟨k 1, k 3, k 2, id, ⟨n 1, n 2, n 3, ⟨n 4,n 6⟩, ⟨n 5,n 7⟩⟩⟩ : Snapshot)
  let prior ← must (blank.addLive (live 5 0))
  for generation in [0,1,Rewards.max64] do
    let a := if generation == 0 then blank else { prior with generation }
    IO.println s!"archived {generation} {snapshot (← must (a.totalsWithLive none))}"
    for id in [0,1,4,5,6,Rewards.max64] do
      for mode in [:11] do
        let s := live id mode
        let updated := ((a.addLive s).bind PortfolioArchive.serialize).map bytes
        let totals := (a.totalsWithLive (some s)).map snapshot
        IO.println s!"merge {generation} {id} {mode} {opt updated} {opt totals}"

def main : IO Unit := do
  counters
  readers
  configs
  stakes
  archives
