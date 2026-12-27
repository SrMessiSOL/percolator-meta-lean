import DecisionGov.ControllerWire

/-! Synthetic engine offsets and deterministic PDA syscall fixtures.
    Byte offsets for the market header, SPL accounts, TWAP and pool are fixed. -/
set_option autoImplicit false
namespace DecisionGov.ControllerWireTests
open ControllerWire MetaWire

private def k := keyOfNat
private def ac (i : Nat) : Info := { key := k i, writable := true }
private def sign (i : Nat) : Info := { ac i with signer := true }
private def named (key : V16.Pubkey) : Info := { key, executable := true }
private def zeros (n : Nat) := ByteArray.mk (Array.replicate n 0)
private def put (d : ByteArray) (i : Nat) (b : ByteArray) :=
  d.extract 0 i ++ b ++ d.extract (i + b.size) d.size
private def bytes (b : Array UInt8) := ByteArray.mk b
private def pd : Pda := {
  find := fun seeds p =>
    if p == squadsProgram then (k 1, 251)
    else if p == residualProgram then (k 40, 220)
    else if p == ataProgram then (k 30, 250)
    else if seeds == ["market-controller".toUTF8, raw (k 1), raw (k 3), raw (k 4)] then (k 2, 249)
    else if seeds == ["retired-market".toUTF8, raw (k 4), raw (k 3)] then (k 5, 248)
    else if seeds == ["shutdown-insurance".toUTF8, raw (k 2), le 1 2] then (k 6, 247)
    else if seeds == ["asset-generation".toUTF8, raw (k 3), le 1 2, le 7 8] then (k 7, 246)
    else (k 255, 0)
  create := fun seeds p =>
    if p == twapProgram && seeds == ["twap_config".toUTF8, raw (k 3), raw (k 22), raw (k 21),
        raw (k 4), le 17 1] then some (k 23)
    else if p == twapProgram && seeds == ["market-0-twap".toUTF8, raw (k 23), le 18 1] then some (k 24)
    else if p == subledgerProgram && seeds == ["subledger_pool".toUTF8, raw (k 21), zeros 8,
      raw (k 3), raw (k 4), zeros 32, zeros 1, zeros 1, zeros 8, zeros 8, zeros 8, le 19 1]
      then some (k 25) else none
}

private def side : AccountWire.SideOffsets := ⟨128,144,160,176,192,208,224,240,248,256,264⟩
private def env : Env := {
  pda := pd
  slots := ⟨96, 832, 0, 4⟩
  insurance := ⟨40,56,72,⟨⟨0,16,32⟩,⟨48,64,80⟩⟩,10⟩
  backing := ⟨⟨96,112⟩,⟨272,288⟩⟩
  sides := ⟨side,side⟩
  mode := 8
  capital := 16
  portfolios := 32
  currentSlot := 88
  clock := 100
  marketId := 304
  portfolioId := 308
  rent := fun _ => 500
  transitAfter := fun _ => some 10
  recovered := some 99
}

private def g := sign 1
private def c := ac 2
private def p := named (k 4)
private def marker := ac 5
private def retired := { marker with owner := controllerProgram, data := markerBytes p.key (k 3) }
private def tok := named tokenProgram
private def sys := named systemProgram
private def sub := named subledgerProgram
private def header (kind : UInt8) := le 0x5045524356313600 8 ++ bytes #[16,0,kind] ++ zeros 5
private def asset (auth : Nat) : ByteArray := Id.run do
  let d := zeros 832
  let d := put (put (put d 24 (raw (k auth))) 56 (raw (k auth))) 88 (raw (k 8))
  let d := put (put d 368 (raw c.key)) 512 (le 10 16)
  let d := put (put d 608 (le 30 16)) 624 (le 2 16)
  return put (put (put d 784 (le 40 16)) 800 (le 1 16)) 816 (le 7 8)
private def slab (auth : Nat) :=
  header 1 ++ raw c.key ++ zeros 166 ++ le 1 2 ++ zeros 248 ++
    le 2 4 ++ le 2 4 ++ le 1 1 ++ zeros 31 ++ le 20 16 ++ le 20 16 ++ zeros 24 ++
    asset auth ++ asset auth
private def market (auth : Nat) : Info :=
  { sign 3 with owner := p.key, data := slab auth }
private def m := market 2
private def change (i n : Nat) : Info := { m with data := put m.data i (le n 1) }
private def token (id owner n : Nat) : Info :=
  { ac id with
    owner := tokenProgram
    data := raw (k 21) ++ raw (k owner) ++ le n 8 ++ zeros 36 ++ le 1 1 ++ zeros 56 }
private def tr := token 10 2 0
private def dst := token 11 8 0
private def govDst := token 12 1 0
private def delegated := { dst with data := put dst.data 72 (le 1 4) }
#guard validateReclaimTokenAccounts c.key (k 8) tr delegated
#guard !validateProviderReturnTokenAccounts c.key (k 8) tr delegated
#guard !validateProviderReturnTokenAccounts c.key (k 8) tr { dst with key := tr.key }
#guard !validateReclaimTokenAccounts c.key (k 8) { tr with data := put tr.data 108 (le 2 1) } dst
#guard !validateReclaimTokenAccounts c.key (k 8) { tr with data := put tr.data 109 (le 2 4) } dst
#guard !validateReclaimTokenAccounts c.key (k 8) { tr with data := put tr.data 129 (le 1 4) } dst
#guard !validateReclaimTokenAccounts c.key (k 8) { tr with owner := k 19 } dst
private def ledger (id : Nat) : Info := { ac id with owner := p.key }
private def ret (mkt dest transit : Info) :=
  [g,c,mkt,dest,transit,ac 13,ac 14,ledger 15,p,tok]
private def backing (mkt : Info) :=
  [g,c,mkt,dst,tr,ac 13,ac 14,ledger 15,ledger 16,p,tok]
private def tags (result : Option Plan) : Option (List UInt8) :=
  result.map fun xs => xs.map fun step => match step with
    | .cpi ix _ => ix.data[0]?.getD 255
    | .writeMarker _ _ => 254
private def run (a : List Info) (input : Array UInt8) :=
  tags (processInstruction env a (bytes input))

#guard raw (k 513) == bytes #[1,2] ++ zeros 30
#guard controllerBump pd g c m p == some 249
#guard (controllerBump pd g c m (ac 4)).isNone
#guard (controllerBump pd (sign 9) c m p).isNone
#guard (controllerBump pd g c { m with owner := k 8 } p).isNone
#guard assetGenerationWitnessAddress pd m.key 1 7 == (k 7, 246)
#guard retiredMarketMarkerState pd marker p.key m.key == some (false,248)
#guard retiredMarketMarkerState pd retired p.key m.key == some (true,248)
#guard (retiredMarketMarkerState pd { retired with data := retired.data.push 1 } p.key m.key).isNone
#guard (retiredMarketMarkerState pd { retired with data := markerBytes p.key (k 9) } p.key m.key).isNone
#guard (run [] #[]).isNone && (run [] #[12]).isNone
#guard run [g,c,m,p] #[0,19] == some [19]
#guard run [g,c,m,p,ac 7] #[0,51,2,0,0,0,0,0] == none
#guard run [g,c,m,p,{ ac 7 with writable := false }] #[0,51,2,0,0,0,0,0] == some [51]
#guard run [g,g,c,m,ac 21,p,marker] #[1,0,15] == some [0]
#guard (run [g,g,c,m,ac 21,p,retired] #[1,0]).isNone
#guard run [g,c,ac 25,m,p,sub] #[2] == some [65,7]
#guard (run [g,c,ac 25,market 8,p,sub] #[2]).isNone
#guard run [g,sign 8,c,m,p,marker] #[3] == some [32,65]
#guard run [g,sign 9,c,m,p,marker] #[3] == some [32]
#guard (run [g,sign 8,c,market 8,p,marker] #[3]).isNone
#guard (run [g,sign 9,c,change 128 1,p,marker] #[3]).isNone
#guard (run [g,sign 9,c,change 214 0,p,marker] #[3]).isNone
#guard (run [g,sign 9,c,m,p,retired] #[3]).isNone

private def cfg : Info := { ac 23 with
  owner := twapProgram
  data := "TWAPCFG1".toUTF8 ++ raw (k 21) ++ raw m.key ++ raw p.key ++ raw (k 22) ++
    zeros 35 ++ bytes #[17,18] ++ zeros 92 ++ le 2 1 ++ zeros 6 }
private def pool : Info := { ac 25 with
  owner := subledgerProgram
  data := "SUBPOOL1".toUTF8 ++ raw (k 21) ++ zeros 8 ++ raw (k 30) ++ zeros 9 ++
    le 19 1 ++ zeros 6 ++ raw m.key ++ raw p.key ++ zeros 112 }
private def externalAdmin (id : Nat) : Info :=
  { m with data := put (slab id) (560+368) (raw (k id)) }
#guard run [g,sign 8,c,externalAdmin 24,p,marker,cfg] #[3] == some [32,65]
#guard run [g,sign 8,c,externalAdmin 25,p,marker,pool] #[3] == some [32,65]
#guard !(validateTwapCustodyAdmin pd g.key m.key p.key
  { cfg with data := put cfg.data 257 (le 1 8) } (k 24) (k 24) (k 24))
#guard !(validateSubledgerCustodyAdmin pd m.key p.key
  { pool with data := put pool.data 89 (le 3 1) } (k 25) (k 25) (k 25))

private def donate := [sign 8,g,c,m,token 9 8 10,tr,ac 13,p,tok]
#guard run donate #[4,10,0,0,0,0,0,0,0] == some [3,9]
#guard (run donate #[4,11,0,0,0,0,0,0,0]).isNone
#guard (run donate #[4,0,0,0,0,0,0,0,0]).isNone
#guard (run donate #[4,1]).isNone

private def close (mark : Info) := [g,c,m,ac 14,ac 13,tr,govDst,p,tok,sys,mark]
#guard run (close marker) #[5] == some [13,2,8,1,254,3,9,2]
#guard run (close { marker with lamports := 500 }) #[5] == some [13,8,1,254,3,9,2]
#guard run (close retired) #[5] == some [13,3,9,2]
#guard run (close retired ++ [ac 17,token 18 2 0,token 19 1 0]) #[5] == some [13,3,9,3,9,2]
#guard (run (close retired ++ [ac 17]) #[5]).isNone
#guard (run (close { marker with owner := k 3 }) #[5]).isNone

private def request := le 2 2 ++ le 7 16 ++ le 3 16
private def requestPlan := processReturnShutdownBacking env (ret m dst tr) request
#guard tags requestPlan == some [52,50,3,9]
#guard match requestPlan with
  | some [.cpi earn _, .cpi principal _, .cpi move _, .cpi rent _] =>
    earn.data == bytes #[52,2,0] ++ le 3 16 && principal.data == bytes #[50,2,0] ++ le 7 16 &&
    earn.accounts.length == 7 && principal.accounts.length == 6 &&
    move.data == bytes #[3] ++ le 10 8 && rent.accounts[1]?.map (·.pubkey) == some dst.key
  | _ => false
#guard tags (processReturnShutdownBacking { env with transitAfter := fun _ => some 11 }
  (ret m dst (token 10 2 1)) request) == some [52,50,3]
#guard (processReturnShutdownBacking env (ret m dst tr) (le 0 2 ++ le (2^64) 16 ++ zeros 16)).isNone
#guard (processReturnShutdownBacking env (ret (change 152 100) dst tr) request).isNone
#guard (processReturnShutdownBacking env (ret m govDst tr) request).isNone
#guard (processReturnShutdownBacking env (ret m dst tr) (zeros 34)).isNone
#guard run (g::c::sign 9::(backing m).drop 2) #[7] == some [65,52,50,52,50,3,9]
#guard (run (g::c::ac 9::(backing m).drop 2) #[7]).isNone
#guard run (ret m govDst tr ++ [ac 6]) #[8,1,0] == some [65,57,65,3,9]
#guard run (ret (market 8) dst tr) #[8,1,0] == some [57,3,9]
#guard (run (ret m govDst tr) #[8,1,0]).isNone
#guard (run (ret (change (560+832+512+128) 1) govDst tr ++ [ac 6]) #[8,1,0]).isNone
#guard run (ret m govDst tr) #[9,0,0] == some [57,3,9]
#guard run (ret (market 8) dst tr) #[9,1,0] == some [65,57,3,9]
#guard (run (ret m govDst (token 10 2 1)) #[9,0,0]).isNone
#guard (run (ret (change 472 0) govDst tr) #[9,0,0]).isNone
#guard run (backing m) #[10,1,0] == some [65,52,50,52,50,3,9]
#guard (run (backing m) #[10,0,0]).isNone
#guard (run (backing m) #[10,0,128]).isNone

private def port : Info := { ac 41 with
  data := header 2 ++ raw m.key ++ raw (k 41) ++ raw (k 42) ++ bytes #[1,0,17,0] ++
    raw (k 42) ++ zeros 168 }
private def active := { port with data := put port.data 196 (le 1 16) }
private def archive := [g,c,m,active,p,g,ac 40,named residualProgram,sys]
#guard run [g,c,m,port,p] #[11] == some [8]
#guard (run [g,c,m,active,p] #[11]).isNone
#guard run (archive ++ [marker]) #[11] == some [7,8]
#guard run (archive ++ [retired]) #[11] == some [8]

end DecisionGov.ControllerWireTests
