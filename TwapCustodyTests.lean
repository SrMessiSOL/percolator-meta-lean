import DecisionGov.TwapCustody

/-! Synthetic v16 layout. PDA stubs match both program ID and ordered seeds.
    The token, authority, market, config and instruction formats are pinned. -/
set_option autoImplicit false
namespace DecisionGov.TwapCustodyTests
open TwapCustody TwapWire
open MetaWire (le word)
open Setup (systemProgram tokenProgram)
open LegacyVote (Account)

private def z (n : Nat) := ByteArray.mk (Array.replicate n 0)
private def k (n : Nat) := le n 32
private def tag (n : Nat) := le n 1
private def put (d : ByteArray) (i : Nat) (b : ByteArray) :=
  d.extract 0 i ++ b ++ d.extract (i + b.size) d.size
private def a (i : Nat) : Account := { key := k i, owner := systemProgram }
private def w (i : Nat) := { a i with writable := true }
private def s (i : Nat) := { a i with signer := true }
private def named (key : ByteArray) : Account := { key, owner := systemProgram }
private def edit (x : Account) (off : Nat) (b : ByteArray) := { x with data := put x.data off b }
private def seeds := ["market-0-twap".toUTF8,k 6,tag 251]
private def rt : Runtime := {
  program := k 80
  find := fun prog args =>
    if prog == Setup.TWAP.squadsProgram && args == ["multisig".toUTF8,k 4,"vault".toUTF8,tag 0]
      then (k 10,249)
    else if prog == controllerProgram && args == ["market-controller".toUTF8,k 10,k 2,k 3]
      then (k 11,248)
    else (k 99,0)
  create := fun prog args => if prog == k 80 && args == seeds then some (k 7) else none
  executable := fun id => [k 3, controllerProgram, subledgerProgram].contains id
}
private def side (i : Nat) : AccountWire.SideOffsets :=
  ⟨i,i+16,i+32,i+48,i+64,i+80,i+96,i+112,i+120,i+128,i+129⟩
private def layout : Layout := {
  market := {
    slots := ⟨128,1024,0,4⟩
    insurance := ⟨16,32,48,⟨⟨0,16,32⟩,⟨48,64,80⟩⟩,1⟩
    mode := 8
    sides := ⟨side 96,side 256⟩
  }
  capital := 64
  portfolios := 80
}
private def base := 464+128
private def slab (authority mode amount : Nat) : Account := Id.run do
  let mut d := le 0x5045524356313600 8 ++ le 16 2 ++ tag 1 ++ z (base+1024-11)
  d := put d 16 (k authority)
  d := put d 464 (le 1 4 ++ le 1 4 ++ tag mode)
  d := put d 480 (le amount 16 ++ le amount 16)
  d := put d (base+24) (k 7 ++ k 7 ++ k 32)
  d := put d (base+368) (k 7)
  d := put d (base+512) (le amount 16)
  return { w 2 with owner := k 3, data := d }

private def live := slab 10 0 100
private def resolved := slab 11 1 100
private def empty := slab 10 0 0
private def p := a 3
private def gov := s 10
private def publicVault := a 10
private def auth := a 7
private def pool := { w 25 with owner := subledgerProgram, signer := true }
private def sub := named subledgerProgram
private def tok := named tokenProgram
private def cp := named controllerProgram
private def c : Config := {
  coinMint := k 1, marketSlab := k 2, percolatorProgram := k 3, squadsMultisig := k 4
  metadaoFutarchy := k 5, configBump := 250, authorityBump := 251
  buybackRemainderBps := 42, externalSurplusRemainderBps := 18, auctionSplitRemainderBps := 14 }
private def cfg (value : Config) (size : Nat := 272) : Account :=
  { w 6 with owner := rt.program, data := (value.serialize (z size)).getD ByteArray.empty }
private def bound := { c with
  custodyPool := pool.key, custodyMode := 1, custodyPrincipal := 100, reservedFloor := 114 }
private def pending := { bound with rehandoffPending := true }
private def protocol := { c with custodyMode := 2 }
private def token (id owner n : Nat) : Account :=
  { w id with
    owner := tokenProgram
    data := k 30 ++ k owner ++ le n 8 ++ z 36 ++ tag 1 ++ z 56 }
private def transit := token 14 7 0
private def destination := token 15 10 0
private def observed (amount : Nat) (key : ByteArray) :=
  if key == transit.key then some (token 14 7 amount).data else none
private def run (accounts : List Account) (ix : ByteArray) (returned : Nat := 100) :=
  TwapCustody.processInstruction rt layout 99 (observed returned) accounts ix
private def written (x : Option Plan) : Option Account := do
  let [value] := (← x).writes | none
  return value
private def saved (x : Option Plan) : Option Config := do
  Config.deserialize (← written x).data
private def calls (x : Option Plan) := x.map fun plan => plan.calls.map (·.data)
private def codes (x : Option Plan) := x.map fun plan => plan.calls.map (·.data[0]?.getD 255)

-- A poolless first handoff must start empty. Older formats lack the attestation byte.
private def operator (config market : Account) :=
  run [gov,config,auth,market,p] (tag 3)
private def start := operator (cfg c) empty
#guard saved start == some protocol
#guard calls start == some ([2,1,0].map fun role => le 65 3 ++ tag role ++ auth.key)
#guard start.any fun plan => plan.calls.all fun call =>
  call.signerSeeds == seeds && call.program == p.key &&
  call.accounts == [(gov.key,true,false),(auth.key,true,false),(empty.key,false,true)]
#guard (operator (cfg c) live).isNone
#guard (operator (cfg c) (slab 11 0 0)).isSome
#guard (operator (cfg c) (slab 12 0 0)).isNone
#guard (operator (cfg bound) empty).isNone
#guard (operator { cfg c with writable := false } empty).isNone
#guard (operator { cfg c 232 with writable := false } empty).any (·.writes.isEmpty)
#guard (operator { cfg c with owner := k 33 } empty).isNone
#guard (operator (cfg { c with authorityBump := 252 }) empty).isNone
#guard (operator (cfg { c with marketSlab := k 3 }) empty).isNone
#guard (run [publicVault,cfg c,auth,empty,p] (tag 3)).isNone
#guard (run [gov,cfg c,auth,empty,p,a 90] (tag 3)).isSome
#guard (run [gov,cfg c,auth,empty,p] (le 3 2)).isNone

-- A pool attests its own principal. On rehandoff only the recorded principal changes.
private def accept (vault current config : Account) (amount : Nat) :=
  run [vault,current,config,auth,live,p] (tag 15 ++ le amount 16)
#guard saved (accept gov pool (cfg { c with reservedFloor := 114 }) 100) == some bound
#guard saved (accept gov pool (cfg c) 100) == some { bound with reservedFloor := 100 }
#guard saved (accept gov pool (cfg { c with reservedFloor := 99 }) 100) ==
  some { bound with reservedFloor := 100 }
#guard (accept publicVault pool (cfg bound) 90).isNone
#guard (accept publicVault pool (cfg c) 90).isNone
#guard (accept gov { pool with owner := k 13 } (cfg c) 90).isNone
#guard (accept gov { pool with signer := false } (cfg c) 90).isNone
#guard (accept gov { pool with key := k 27 } (cfg bound) 90).isNone
#guard (accept gov pool (cfg c 232) 90).isNone
#guard (accept gov pool (cfg c) (2^64)).isNone
#guard (accept gov pool (cfg { bound with reservedFloor := 99 }) 90).isNone
#guard (accept gov pool (cfg { bound with reservedFloor := max128 }) 90).isNone
#guard (accept gov pool (cfg { bound with reservedFloor := max128-1 }) 102).isNone
#guard (run [gov,pool,cfg c,auth,live,p,a 8] (tag 15 ++ le 90 16)).isNone
#guard (run [gov,pool,cfg c,auth,live,p] (tag 15 ++ le 90 8)).isNone
#guard saved (accept gov pool (cfg bound 264) 90) ==
  some { c with custodyPool := pool.key, reservedFloor := 114 }

-- Owner exit, pending flag, then a live principal reduction from 100 to 60.
private def witness := le 42 8 ++ le 101 8
private def back (vault config market : Account) := [vault,config,auth,pool,market,p,sub]
private def ownerTail := [s 31,w 32,w 33,w 34,w 35,a 36,tok]
private def exitIx := tag 16 ++ witness
private def ownerExit := run (back publicVault (cfg bound) live ++ ownerTail) exitIx
#guard calls ownerExit == some [tag 7, tag 13 ++ witness]
#guard (ownerExit.map fun plan => plan.calls.map (·.signerSeeds)) == some [seeds,[]]
#guard saved ownerExit == some pending
#guard saved (written ownerExit >>= fun config => accept publicVault pool config 60) ==
  some { bound with custodyPrincipal := 60, reservedFloor := 74 }
#guard (run (back publicVault (cfg pending) live ++ ownerTail) exitIx).isNone
#guard (run (back gov (cfg bound) live ++ ownerTail) exitIx).isNone
#guard (run (back publicVault (cfg bound) resolved ++ ownerTail) exitIx).isNone
#guard (run (back publicVault (cfg bound) live ++ ownerTail) (tag 16)).isNone
#guard (run (back publicVault (cfg bound) live ++ ownerTail.dropLast) exitIx).isNone
#guard (run (back publicVault (cfg bound) live ++ [a 31] ++ ownerTail.drop 1) exitIx).isNone
#guard (run (back publicVault (cfg bound) live ++ [s 31,a 32] ++ ownerTail.drop 2) exitIx).isNone
#guard (run (back publicVault (cfg bound) live) (tag 16)).isNone
#guard codes (run (back gov (cfg bound) live) (tag 16)) == some [7]
#guard codes (run (back publicVault (cfg bound) resolved) (tag 16)) == some [11,7]
#guard codes (run (back publicVault (cfg bound) (slab 11 1 0)) (tag 16)) == some [7]
#guard (run (back publicVault (cfg bound) (edit resolved 528 (tag 1))) (tag 16)).isNone
#guard (run (back publicVault (cfg bound) (edit resolved 544 (tag 1))) (tag 16)).isNone
#guard (run (back publicVault (cfg bound) { resolved with owner := k 90 }) (tag 16)).isNone
#guard (run (back publicVault (cfg c) resolved) (tag 16)).isNone

-- Protocol return checks empty/nondelegated transit, governance destination,
-- empty resolved state, all TWAP roles and exact post-withdrawal credit.
private def terminal (config source market tr dst : Account) :=
  [config,auth,source,market,tr,dst,w 16,a 17,p,sub,tok]
private def redeem (config source market : Account) :=
  run (terminal config source market transit destination) (tag 19)
private def redeemPool := redeem (cfg bound) pool resolved
private def redeemProtocol := redeem (cfg protocol) (a 0) resolved
#guard calls redeemPool == some [tag 10,le 57 3 ++ le 100 16,tag 3 ++ le 100 8,tag 9]
#guard codes redeemProtocol == some [57,3,9]
#guard (redeemPool.map fun plan => plan.calls.map (·.program)) ==
  some [subledgerProgram,p.key,tokenProgram,tokenProgram]
#guard (redeemPool.map fun plan => plan.calls.map (·.signerSeeds)) == some [[],seeds,seeds,seeds]
#guard match redeemPool with
  | some plan => plan.calls.getLast?.map (·.accounts) ==
      some [(transit.key,false,true),(destination.key,false,true),(auth.key,true,false)]
  | none => false
#guard (redeem (cfg c) (a 0) resolved).isNone
#guard (redeem (cfg { protocol with custodyPrincipal := 1 }) (a 0) resolved).isNone
#guard (redeem (cfg protocol) pool resolved).isNone
#guard (redeem (cfg bound) { pool with owner := k 20 } resolved).isNone
#guard (redeem (cfg bound) pool live).isNone
#guard (redeem (cfg bound) pool (slab 10 1 100)).isNone
#guard (redeem (cfg bound) pool (slab 11 1 0)).isNone
#guard (redeem (cfg bound) pool (slab 11 1 (2^64))).isNone
#guard (redeem (cfg bound) pool (edit resolved (base+24) (k 8))).isNone
#guard (redeem (cfg bound) pool (edit resolved (base+56) (k 8))).isNone
#guard (redeem (cfg bound) pool (edit resolved (base+368) (k 8))).isNone
private def withdraw (tr dst : Account) (n : Nat := 100) :=
  run (terminal (cfg bound) pool resolved tr dst) (tag 19) n
#guard (withdraw transit destination 99).isNone
#guard (withdraw transit destination 101).isNone
#guard (withdraw (token 14 7 1) destination).isNone
#guard (withdraw transit (token 15 12 0)).isNone
#guard (withdraw (edit transit 72 (tag 1)) destination).isNone
#guard (withdraw transit (edit destination 121 (tag 1))).isNone
#guard (withdraw transit (edit destination 129 (tag 1))).isNone
#guard (withdraw transit (edit destination 0 (k 99))).isNone
#guard (withdraw transit { destination with key := transit.key }).isNone
#guard (withdraw transit { destination with writable := false }).isNone
#guard (TwapCustody.processInstruction rt layout 0 (fun _ => none)
  (terminal (cfg bound) pool resolved transit destination) (tag 19)).isNone

-- Controller tag 7 receives TWAP as the third meta, not as market authority.
private def backing (config ctrl : Account) :=
  [config,auth,publicVault,ctrl,resolved,w 40,w 41,w 42,a 43,w 44,w 45,p,cp,tok]
private def backingPlan := run (backing (cfg protocol) (a 11)) (tag 20)
#guard match backingPlan with
  | some { calls := [call], .. } => call.program == controllerProgram && call.data == tag 7 &&
      call.signerSeeds == seeds && call.accounts ==
      [(k 10,false,false),(k 11,false,false),(k 7,true,false),(k 2,false,true),
       (k 40,false,true),(k 41,false,true),(k 42,false,true),(k 43,false,false),
       (k 44,false,true),(k 45,false,true),(k 3,false,false),(tokenProgram,false,false)]
  | _ => false
#guard codes (run (backing (cfg c 232) (a 11)) (tag 20)) == some [7]
#guard (run (backing (cfg bound) (a 11)) (tag 20)).isNone
#guard (run (backing (cfg c) (a 12)) (tag 20)).isNone
#guard (run (backing (cfg c) (a 11) ++ [a 12]) (tag 20)).isNone
#guard (run (backing (cfg c) (a 11)) (le 20 2)).isNone
#guard (run (backing (cfg { c with market0Domain := 1 }) (a 11)) (tag 20)).isNone

-- The donor alone signs the SPL transfer and TWAP signs the insurance top-up.
private def donate (donor source : Account) :=
  [donor,cfg c,auth,source,transit,live,w 16,p,tok]
private def src := token 37 38 100
private def donation := tag 17 ++ le 100 8
private def gift := run (donate (s 38) src) donation
#guard calls gift == some [tag 3 ++ le 100 8,tag 9 ++ le 100 16]
#guard gift.any fun plan => plan.calls.map (·.program) == [tokenProgram,p.key] &&
  plan.calls.map (·.signerSeeds) == [[],seeds] && plan.writes.isEmpty
#guard (run (donate (s 38) src ++ [a 56]) donation).isSome
#guard (run (donate (a 38) src) donation).isNone
#guard (run (donate (s 39) src) donation).isNone
#guard (run (donate (s 38) (edit src 0 (k 9))) donation).isNone
#guard (run (donate (s 38) src) (tag 17 ++ le 101 8)).isNone
#guard (run (donate (s 38) src) (tag 17 ++ z 8)).isNone
#guard (run (donate (s 38) src) (tag 17 ++ le 1 16)).isNone
#guard (TwapCustody.processInstruction { rt with executable := fun _ => false } layout 0
  (observed 100) (donate (s 38) src) donation).isNone

-- Existing fee, setup and auction dispatch is still delegated.
#guard (run [] ByteArray.empty).isNone && (run [] (tag 1)).isNone && (run [] (tag 22)).isNone
#guard codes (run [gov,cfg c,auth,live,p] (tag 18 ++ z 16)) == some [55,51,51]
#guard (run [] (tag 8)).isNone

end DecisionGov.TwapCustodyTests
