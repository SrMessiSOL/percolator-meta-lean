import DecisionGov.ControllerWire
import Std.Data.HashMap

/- Compare the controller's public key derivations, account guards and pure
   proxy policy with the pinned Rust bodies over identical raw input data. -/
set_option autoImplicit false
open DecisionGov.ControllerWire DecisionGov.Controller
open DecisionGov.V16 (Pubkey)

private def csv (data : Array UInt8) := String.intercalate "," (data.toList.map toString)
private def seeds (parts : Seeds) := String.intercalate ";" (parts.map (fun s => csv s.data))
private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw <| IO.userError "invalid controller integer"
  return n
private def byte (s : String) : IO UInt8 := do
  let n ← number s
  if n > 255 then throw <| IO.userError "invalid byte"
  return n.toUInt8
private def bytes (s : String) : IO ByteArray := do
  if s == "-" then return ByteArray.empty
  return ByteArray.mk (← (s.splitOn ",").mapM byte).toArray
private def key (s : String) : IO Pubkey := do
  let a := (← bytes s).data
  if h : a.size = 32 then return ⟨a,h⟩
  throw <| IO.userError "invalid key"
private def loadPda (path : String) : IO Pda := do
  let mut answers : Std.HashMap String (Pubkey × UInt8) := {}
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let [query,addr,bump] := line.trimAscii.toString.splitOn "\t"
      | throw <| IO.userError "invalid address query"
    answers := answers.insert query (← key addr, ← byte bump)
  if answers.size != 182 then throw <| IO.userError "missing controller addresses"
  -- A query includes the exact raw seed vector built by the model and the
  -- program id. The two address operations have separate lookup spaces.
  let lookup := fun (kind : String) parts (pid : Pubkey) =>
    answers[s!"{kind};{csv pid.toArray};{seeds parts}"]!
  return ⟨lookup "find", fun parts pid => some (lookup "create" parts pid).1⟩

private def render {α : Type} (v : Option (Option α)) (f : α → String) :=
  match v with
  | none => "err"
  | some none => "-"
  | some (some x) => f x

private def wire (d : ByteArray) (fee stale delay : UInt64) : IO Unit := do
  let policy := validateAdminInstructionData d (ByteArray.mk (Array.replicate 32 9))
  let update := validateTradeFeeUpdate d fee
  let resolve := validatePermissionlessResolveUpdate d stale delay
  let restart := render (restartAssetIndex d) toString
  let gen := render (generationBoundAsset d) fun x =>
    s!"{x.index}/{x.nativeTailLen}/{x.permitsUnconfigured}"
  IO.println s!"wire {policy} {update} {resolve} {restart} {gen}"

private def address (a : Pubkey × UInt8) := s!"{csv a.1.toArray}/{a.2}"

private def controller (pd : Pda) (g m p : Pubkey) : IO Unit := do
  let c := controllerAddress pd g m p
  let retired := retiredMarketAddress pd p m
  IO.println s!"controller {address c} {address retired} {seeds (signerSeeds g m p c.2)}"
  for (target,owner,executable) in [(c.1,p,true),(g,p,true),(c.1,g,true),(c.1,p,false)] do
    let bump := controllerBump pd {key := g} {key := target} {key := m, owner} {key := p, executable}
    IO.println s!"bump {(bump.map toString).getD "-"}"

private def custody (pd : Pda) (g m p : Pubkey) (a : Info) (admin auth op : Pubkey) : IO Unit := do
  let twap := validateTwapCustodyAdmin pd g m p a admin auth op
  let sub := validateSubledgerCustodyAdmin pd m p a admin auth op
  let combined := validateConstrainedCustodyAdmin pd g m p a admin auth op
  IO.println s!"custody {twap} {sub} {combined}"

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "build/differential"
  let pd ← loadPda (dir ++ "/controller_addresses.tsv")
  for line in (← IO.FS.readFile (dir ++ "/controller_cases.tsv")).splitOn "\n" do
    if line.isEmpty then continue
    match line.trimAscii.toString.splitOn "\t" with
    | ["wire",d,fee,stale,delay] =>
      wire (← bytes d) (← number fee).toUInt64 (← number stale).toUInt64 (← number delay).toUInt64
    | ["controller",g,m,p] =>
      controller pd (← key g) (← key m) (← key p)
    | ["asset",c,m,index,generation] =>
      let i := (← number index).toUInt16
      let operator := shutdownInsuranceOperatorAddress pd (← key c) i
      let witness := assetGenerationWitnessAddress pd (← key m) i (← number generation).toUInt64
      IO.println s!"asset {address operator} {address witness}"
    | ["marker",addr,owner,data,p,m] =>
      let a : Info := { key := ← key addr, owner := ← key owner, data := ← bytes data }
      let answer := retiredMarketMarkerState pd a (← key p) (← key m)
      let state := answer.map fun (ok,b) => s!"{ok}/{b}"
      IO.println s!"marker {state.getD "-"}"
    | ["custody",g,m,p,addr,owner,data,admin,auth,op] =>
      let a : Info := { key := ← key addr, owner := ← key owner, data := ← bytes data }
      custody pd (← key g) (← key m) (← key p) a (← key admin) (← key auth) (← key op)
    | _ => throw <| IO.userError "invalid controller case"
