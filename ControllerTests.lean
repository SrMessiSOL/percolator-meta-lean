import DecisionGov.Controller

/-! Proxy-admin policy vectors from market-controller/src/lib.rs at d1a147c.
Addresses below are deterministic test doubles for the runtime PDA functions. -/
set_option autoImplicit false
namespace DecisionGov.ControllerTests
open Controller

private def bytes (xs : Array UInt8) : ByteArray := ⟨xs⟩
private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def key (b : UInt8) : ByteArray := ⟨Array.replicate 32 b⟩
private def le16 (x : UInt16) : ByteArray := bytes #[x.toUInt8, (x >>> 8).toUInt8]
private def le64 (x : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:8] do
    b := b.push ((x >>> UInt64.ofNat (8*i)).toUInt8)
  return b

private def witnessKey (market : ByteArray) (index : UInt16) (id : UInt64) :=
  market.extract 0 22 ++ le16 index ++ le64 id

private def ctx : Context where
  governance := { key := key 1, signer := true }
  controller := { key := key 2 }
  market := { key := key 3, writable := true }
  program := key 4
  marketOwner := key 4
  executable := true
  controllerAddress := fun gov m p =>
    if gov == key 1 && m == key 3 && p == key 4 then key 2 else key 0
  witnessAddress := witnessKey
  tradeFeeBps := some 50
  resolvePolicy := some (50, 20)
  generation := fun i => if i == 0 then .configured 1 else .configured 7
  insuranceRoles := fun _ => some (key 2, key 2)

private def witness (index : UInt16) (id : UInt64) : Account :=
  { key := witnessKey ctx.market.key index id }

private def ok (d : ByteArray) (tail : Array Account := #[]) (c : Context := ctx) :=
  (processProxyAdmin c d tail).isSome

private def metas : Array Account := #[⟨key 2, true, false⟩, ⟨key 3, false, true⟩]

-- Check all 256 tags, including opcodes beyond the known v16 range.
#guard ((List.range 256).filter fun i => adminTagAllowed i.toUInt8) ==
  [19, 34, 35, 37, 38, 40, 49, 51, 55, 58, 62, 69]
#guard !(ok (zeros 0))
#guard ([3, 4, 9, 13, 24, 32, 41, 50, 52, 56, 57, 59, 60, 61, 65, 255] : List UInt8).all
  (fun tag => !(ok (bytes #[tag] ++ zeros 147)))

private def resolve := bytes #[19]
#guard processProxyAdmin ctx resolve == some metas
#guard !(ok resolve #[] { ctx with governance := { key := key 1 } })
#guard !(ok resolve #[] { ctx with executable := false })
#guard !(ok resolve #[] { ctx with marketOwner := key 9 })
#guard !(ok resolve #[] { ctx with controller := { key := key 9 } })
#guard !(ok resolve #[] { ctx with governance := { key := key 9, signer := true } })
#guard !(ok resolve #[] { ctx with market := { key := key 9 } })
#guard !(ok resolve #[] { ctx with program := key 9, marketOwner := key 9 })
#guard ok resolve #[] { ctx with
  tradeFeeBps := none
  resolvePolicy := none
  generation := fun _ => .readError }

private def fee (bps : UInt64) := bytes #[55] ++ le64 bps
#guard ok (fee 50) && ok (fee 49) && !(ok (fee 51))
#guard !(ok (fee 0x1000000000000001))
#guard !(ok ((fee 50).extract 0 8)) && !(ok (fee 50 ++ zeros 1))
#guard !(ok (fee 0) #[] { ctx with tradeFeeBps := none })
#guard ok (fee 0xffffffffffffffff) #[] { ctx with tradeFeeBps := some 0xffffffffffffffff }

private def deadlines (stale delay : UInt64) := bytes #[38] ++ le64 stale ++ le64 delay
#guard ok (deadlines 50 20) && ok (deadlines 49 19)
#guard !(ok (deadlines 51 20)) && !(ok (deadlines 50 21))
#guard !(ok (deadlines 49 21)) && !(ok (deadlines 51 19))
#guard !(ok ((deadlines 50 20).extract 0 16)) && !(ok (deadlines 50 20 ++ zeros 1))
#guard !(ok (deadlines 10 10) #[] { ctx with resolvePolicy := none })
#guard ok (deadlines 50 20) #[] { ctx with resolvePolicy := some (0, 0) }
#guard ok (deadlines 51 20) #[] { ctx with resolvePolicy := some (0, 20) }
#guard !(ok (deadlines 51 21) #[] { ctx with resolvePolicy := some (0, 20) })
#guard ok (deadlines 50 21) #[] { ctx with resolvePolicy := some (50, 0) }
#guard !(ok (deadlines 51 21) #[] { ctx with resolvePolicy := some (50, 0) })

private def backing (bps share : UInt16) := bytes #[51] ++ le16 3 ++ le16 bps ++ le16 share
private def w := witness 1 7
#guard generationBoundAsset (backing 0 0) == some (some ⟨1, 0, false⟩)
#guard ok (backing 0 0) #[w] && !(ok (backing 0 0) #[witness 3 7])
#guard !(ok (backing 1 0) #[w]) && !(ok (backing 1 5000) #[w]) && !(ok (backing 0 1) #[w])
#guard !(ok ((backing 0 0).extract 0 6) #[w])

private def lifecycle (action : UInt8) (authority operator : ByteArray) :=
  bytes #[40, action] ++ le16 1 ++ le64 100 ++ le64 1000000 ++
    authority ++ operator ++ key 8 ++ key 9
private def activation := lifecycle 0 (key 2) (key 2)
#guard ok activation #[w]
#guard !(ok (lifecycle 0 (key 5) (key 5)) #[w])
#guard !(ok (lifecycle 0 (key 2) (key 5)) #[w])
#guard !(ok (lifecycle 0 (key 5) (key 2)) #[w])
#guard !(ok (activation.extract 0 147) #[w])
#guard !(ok (lifecycle 1 (key 2) (key 2)) #[w])
#guard ok (lifecycle 2 (key 8) (key 9)) #[w] && ok (lifecycle 3 (key 8) (key 9)) #[w]
private def fresh : Context := { ctx with generation := fun _ => .invalidAsset }
#guard ok activation #[witness 1 0] fresh
#guard !(ok activation #[w] fresh) && !(ok activation #[] fresh)
#guard !(ok (lifecycle 3 (key 2) (key 2)) #[witness 1 0] fresh)
#guard !(ok activation #[witness 1 0] { ctx with generation := fun _ => .readError })

private def oracle (tag : UInt8) (index : UInt16) := bytes #[tag] ++ le16 index ++ zeros 16
private def restart := oracle 69 1
#guard restartAssetIndex (oracle 69 0x1234) == some (some 0x1234)
#guard restartAssetIndex (restart.extract 0 18) == none
#guard restartAssetIndex resolve == some none
#guard ok restart #[w] && !(ok (restart ++ zeros 1) #[w])
#guard !(ok restart #[w] { ctx with insuranceRoles := fun _ => none })
#guard !(ok restart #[w] { ctx with insuranceRoles := fun _ => some (key 9, key 2) })
#guard !(ok restart #[w] { ctx with insuranceRoles := fun _ => some (key 2, key 9) })

-- Only slot zero of the original generation keeps the witness-free wire.
#guard ok (oracle 62 0) && ok (oracle 62 0) #[witness 0 1]
#guard !(ok (oracle 62 0) #[] { ctx with generation := fun _ => .configured 2 })
#guard ok (oracle 62 0) #[witness 0 2] { ctx with generation := fun _ => .configured 2 }
#guard !(ok (oracle 62 1) #[] { ctx with generation := fun _ => .configured 1 })
#guard !(ok restart #[witness 1 6]) && !(ok restart #[witness 2 7])
#guard !(ok restart #[{ key := witnessKey (key 9) 1 7 }])
#guard !(ok restart #[{ w with writable := true }]) && !(ok restart #[{ w with signer := true }])
#guard !(ok restart #[w, w])

-- Hybrid oracle leg accounts are forwarded unchanged, excluding the final witness.
private def legs : Array Account := #[⟨key 8, false, true⟩, ⟨key 9, true, false⟩]
private def hybrid := oracle 34 5 ++ bytes #[2] ++ zeros 136
#guard generationBoundAsset hybrid == some (some ⟨5, 2, false⟩)
#guard processProxyAdmin ctx hybrid (legs.push (witness 5 7)) == some (metas ++ legs)
#guard !(ok hybrid legs) && !(ok hybrid #[witness 5 7])
#guard (generationBoundAsset (hybrid.extract 0 155)).isNone
#guard (generationBoundAsset (oracle 35 3 ++ zeros 16)) == some (some ⟨3, 0, false⟩)
#guard (generationBoundAsset resolve) == some none
#guard processProxyAdmin ctx resolve legs == some (metas ++ legs)

end DecisionGov.ControllerTests
