import DecisionGov.TwapWire

set_option autoImplicit false
namespace DecisionGov.TwapWireTests
open TwapWire
open MetaWire (le word)
open LegacyVote (Account)
open Setup (tokenProgram systemProgram)

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def k (x : Nat) := le x 32
private def tag (x : Nat) := le x 1
private def edit (d : ByteArray) (o : Nat) (v : ByteArray) :=
  d.extract 0 o ++ v ++ d.extract (o+v.size) d.size
private def trim (d : ByteArray) (n : Nat) := d.extract 0 n
private def prog := k 80

-- These stubs deliberately bind full seed lists including the bump.
private def find (program : ByteArray) (s : List ByteArray) : ByteArray × UInt8 :=
  if program == prog && s == ["twap_config".toUTF8,k 2,k 4,k 1,k 3] then (k 6,250)
  else if program == prog && s == ["market-0-twap".toUTF8,k 6] then (k 7,251)
  else if program == prog && s == ["twap_book".toUTF8,k 6] then (k 8,252)
  else if program == prog && s == ["twap_book_escrow".toUTF8,k 6] then (k 9,253)
  else if program == Setup.TWAP.squadsProgram &&
    s == ["multisig".toUTF8,k 4,"vault".toUTF8,tag 0] then (k 10,249)
  else if program == ataProgram && s == [k 11,tokenProgram,k 1] then (k 12,248)
  else if program == ataProgram && s == [k 11,tokenProgram,k 13] then (k 14,247)
  else (k 99,0)

private def rt : Runtime := {
  program := prog, find
  create := fun p s =>
    let (addr,bump) := find p s.dropLast
    if bump != 0 && s.getLast? == some (tag bump.toNat) then some addr else none
  executable := (· == k 3)
  assetLayout := some (⟨128,1024,0,4⟩,0) } -- synthetic v16 layout

private def a (id : Nat) : Account := { key := k id, owner := systemProgram }
private def w (id : Nat) := { a id with writable := true }
private def sig (id : Nat) := { w id with signer := true }
private def owned (id : Nat) (data : ByteArray) := { w id with owner := prog, data }
private def dispatch (accounts : List Account) (ix : ByteArray) (now : UInt64 := 100) :=
  processInstruction rt now accounts ix
private def written (p : Option Plan) : Option ByteArray := do
  let [x] := (← p).writes | none
  return x.data
private def calls (p : Option Plan) : Option (List ByteArray) := do
  return (← p).calls.map (·.data)

-- Independently constructed bytes, including nonzero legacy padding.
private def base := "TWAPCFG1".toUTF8 ++ k 1 ++ k 2 ++ k 3 ++ k 4 ++ k 5 ++
  le 8000 2 ++ tag 0 ++ tag 250 ++ tag 251 ++ le max128 16 ++ zeros 36
private def cfgBytes := base ++ zeros 47
private def cfg := owned 6 cfgBytes
private def c : Config := {
  coinMint := k 1, marketSlab := k 2, percolatorProgram := k 3, squadsMultisig := k 4
  metadaoFutarchy := k 5, configBump := 250, authorityBump := 251 }
private def digit := le 999999999999 5
private def carries := { c with
  buybackRemainderBps := 9999, externalSurplusRemainderBps := 9999, auctionSplitRemainderBps := 9999 }
private def old := base ++ digit ++ le 65535 2
private def custody := base ++ k 25 ++ digit ++ le 65535 2
private def padded := base ++ k 25 ++ le max64 8 ++ tag 2 ++ tag 1 ++ digit ++ k 90
private def old200 := trim cfgBytes 200

#guard cfgBytes.size == 272 && Config.deserialize cfgBytes == some c
#guard validateExitConfig old200 && (Config.deserialize old200).isNone
#guard !(validateExitConfig (edit old200 0 (tag 0)))
#guard (List.range 274).all fun n =>
  let d := trim (cfgBytes ++ zeros 1) n
  validateExitConfig d == (n == 200 || n == 232 || n == 264 || n >= 272)
#guard Config.deserialize old == some carries
#guard Config.deserialize custody == some {carries with custodyPool := k 25}
#guard (Config.deserialize (trim padded 264)).isNone -- 5 principal bytes become an invalid carry
#guard Config.deserialize padded == some {carries with
  custodyPool := k 25, custodyPrincipal := max64, custodyMode := 2, rehandoffPending := true}
#guard (Config.deserialize padded >>= (·.serialize padded)) == some padded
#guard carries.serialize old == some (base ++ digit ++ zeros 2)
#guard (Config.deserialize custody >>= (·.serialize custody)) == some (base ++ k 25 ++ digit ++ zeros 2)
#guard (c.serialize old200).isNone
#guard (Config.serialize {c with externalSurplusRemainderBps := 10000} cfgBytes).isNone
#guard (Config.serialize {c with reservedFloor := 2^128} cfgBytes).isNone
#guard (Config.deserialize (edit cfgBytes 265 (tag 3))).isNone
#guard (Config.deserialize (edit cfgBytes 266 (tag 2))).isNone
#guard (Config.deserialize (edit old 225 (le (10000^3) 5))).isNone
#guard Config.deserialize (base ++ le 456 2 ++ zeros 5) == some {c with buybackRemainderBps := 456}

private def msBytes := Setup.TWAP.multisigDisc ++ k 31 ++ k 5 ++ le 1 2 ++ le 604800 4 ++
  zeros 17 ++ tag 250 ++ le 1 4 ++ k 5 ++ tag 7
private def ms := { a 4 with owner := Setup.TWAP.squadsProgram, data := msBytes }
private def initCfg (multisig : Account) (newCfg : Account) :=
  dispatch [sig 31,a 1,a 2,newCfg,multisig,a 5,a 3,a 0] (tag 0)
#guard written (initCfg ms (w 6)) == some cfgBytes
#guard ((initCfg ms (w 6)).bind (·.creation)).map (·.bytes) == some 272
#guard (initCfg ms cfg).isNone && (initCfg ms (w 7)).isNone
#guard (initCfg {ms with data := edit msBytes 74 (le 604799 4)} (w 6)).isNone

private def vault := sig 10
private def setCfg (d : ByteArray) (ix : ByteArray) :=
  written (dispatch [vault,owned 6 d] ix)
private def floorIx (n : Nat) := tag 4 ++ le n 16
private def realFloor := edit cfgBytes 173 (le 75 16)
#guard setCfg cfgBytes (floorIx 75) == some realFloor
#guard setCfg realFloor (floorIx 75) == some realFloor
#guard setCfg realFloor (floorIx 76) == some (edit cfgBytes 173 (le 76 16))
#guard (setCfg realFloor (floorIx 74)).isNone && (setCfg realFloor (floorIx max128)).isNone
#guard (setCfg old200 (floorIx 1)).isNone && (setCfg cfgBytes (tag 4 ++ zeros 15)).isNone
#guard (dispatch [a 10,cfg] (floorIx 1)).isNone && (dispatch [sig 11,cfg] (floorIx 1)).isNone
#guard (dispatch [vault,{cfg with owner := k 99}] (floorIx 1)).isNone
#guard (dispatch [vault,{cfg with writable := false}] (floorIx 1)).isNone
#guard setCfg old (tag 2 ++ le 10000 2) ==
  some (edit base 168 (le 10000 2) ++ le 99999999 5 ++ zeros 2)
#guard (setCfg cfgBytes (tag 2 ++ le 10001 2)).isNone
#guard (setCfg (edit cfgBytes 189 (le 1 2)) (tag 2 ++ le 10000 2)).isNone

private def tok (id owner mint amount : Nat) : Account := { w id with
  owner := tokenProgram, data := k mint ++ k owner ++ le amount 8 ++ zeros 36 ++ tag 1 ++ zeros 56 }
private def dirty (t : Account) (i : Nat) := { t with data := edit t.data i (tag 1) }
private def savings := tok 15 7 13 0
private def econ (sink : Account) (bps buy : Nat) :=
  written (dispatch [vault,owned 6 padded,sink] (tag 14 ++ le bps 2 ++ le buy 2))
#guard econ savings 2000 10000 == some (edit (edit padded 189 (le 2000 2 ++ le 10000 2 ++ k 15))
  267 (le 99999999 5))
#guard (econ (a 0) 0 0).isSome && (econ (a 0) 1 0).isNone
#guard (econ savings 2001 0).isNone && (econ savings 0 10001).isNone
#guard (econ (tok 15 9 13 0) 1 2).isNone
#guard [72,121,129].all (fun i => (econ (dirty savings i) 1 2).isNone)
#guard (unpackToken (edit savings.data 109 (tag 2))).isNone
#guard (unpackToken (trim savings.data 164)).isNone

private def ce := tok 16 9 1 0
private def su := tok 17 9 13 0
private def holding := tok 18 7 13 5
private def sink := tok 19 20 1 0
private def reserve := le 2 16 ++ le 1 16
private def head := "TWAPBOK1".toUTF8 ++ k 6 ++ k 1 ++ k 13 ++ k 16 ++ k 17 ++ k 19 ++
  reserve ++ le 15 8 ++ le 115 8 ++ tag 0 ++ tag 1 ++ tag 252 ++ tag 253 ++
  k 18 ++ le 5 8 ++ le 120 8
private def bookBytes := head ++ zeros (32*178)
private def book := owned 8 bookBytes
private def initBook (duration limit : Nat) (h : Account := holding) (s : Account := sink)
    (now : UInt64 := 100) :=
  dispatch [vault,cfg,w 8,a 9,ce,su,h,a 1,a 13,a 0,s]
    (tag 5 ++ reserve ++ le duration 8 ++ tag 1 ++ le 5 8 ++ le limit 8) now

#guard written (initBook 15 120) == some bookBytes
#guard ((initBook 15 120).bind (·.creation)).map (·.bytes) == some 5996
#guard (initBook 15 115).isSome && (initBook 15 114).isNone
#guard (initBook 0 120).isNone && (initBook (2^63) max64).isNone
#guard (initBook 15 max64 holding sink 0xfffffffffffffff1).isNone
#guard (initBook 15 120 (dirty holding 129)).isNone && (initBook 15 120 holding ce).isNone
#guard (initBook 15 120 {holding with owner := k 5}).isNone
#guard (initBook 15 120 holding (dirty sink 72)).isNone
#guard (initBook 15 120 (dirty holding 72)).isSome -- no delegate gate on this holding at init
#guard written (dispatch [vault,cfg,w 8,a 9,ce,su,holding,a 1,a 13,a 0]
  (tag 5 ++ reserve ++ le 15 8 ++ tag 0 ++ le 5 8)) ==
  some (edit (edit (edit bookBytes 168 (k 0)) 249 (tag 0)) 292 (le max64 8))

private def legacy (l : BookLayout) := trim head l.header ++ zeros (32*l.slotSize)
#guard [current,preCutoff,legacyBidFee,legacyHolding,initial].map BookLayout.size ==
  [5996,5988,5476,5468,5436]
#guard (current :: exitLayouts).all fun l =>
  match loadExitBookHeader (legacy l) with
  | none => false
  | some (h,decoded) => decoded == l && h.config == k 6 && h.coinMint == k 1 &&
    h.collateralMint == k 13 && h.coinEscrow == k 16 && h.settlementUsd == k 17 &&
    h.coinSink == k 19 && h.reserveNum == 2 && h.reserveDen == 1 && h.roundLength == 15 &&
    h.roundEnd == 115 && h.holding == (if l == initial then k 0 else k 18) &&
    h.bidFee == (if l.header >= 292 then 5 else 0) &&
    h.sinkCutoffSlot == (if l == current then 120 else max64) &&
    h.bookBump == 252 && h.escrowBump == 253 && h.state == 0 && h.sinkMode == 1
#guard exitLayouts.all (fun l => (loadBookHeader (legacy l)).isNone &&
  (loadExitBookHeader (legacy l ++ tag 0)).isNone)
#guard (loadBookHeader (bookBytes ++ k 42)).isSome
#guard (loadExitBookHeader (edit bookBytes 0 (tag 0))).isNone
#guard (loadExitBookHeader (trim bookBytes 5995)).isNone
#guard (readSlot bookBytes current 32).isNone && (readSlot bookBytes current 31).isSome

private def setBook (ix : ByteArray) (extra : List Account := []) (b : Account := book) :=
  written (dispatch ([vault,cfg,b] ++ extra) ix)
#guard setBook (tag 12 ++ le 4 8) == some (edit bookBytes 284 (le 4 8))
#guard (setBook (tag 12 ++ le 5 8)).isSome && (setBook (tag 12 ++ le 6 8)).isNone
#guard setBook (tag 6 ++ le max128 16 ++ le 3 16) ==
  some (edit bookBytes 200 (le max128 16 ++ le 3 16))
#guard (setBook (tag 6 ++ zeros 32)).isNone
#guard (setBook (tag 6 ++ reserve) [] (owned 8 (edit bookBytes 8 (k 20)))).isNone
#guard exitLayouts.all (fun l => (setBook (tag 6 ++ reserve) [] (owned 8 (legacy l))).isNone)
#guard setBook (tag 10 ++ tag 0 ++ le 1 8) ==
  some (edit (edit (edit bookBytes 168 (k 0)) 249 (tag 0)) 292 (le max64 8))
#guard setBook (tag 10 ++ tag 1) [sink] == some (edit bookBytes 292 (le max64 8))
#guard setBook (tag 10 ++ tag 1 ++ le 1 8) [sink] == some (edit bookBytes 292 (le 1 8))
#guard [16,17,18].all fun id => (setBook (tag 10 ++ tag 1) [tok id 20 1 0]).isNone
#guard (setBook (tag 10 ++ tag 2) [sink]).isNone && (setBook (tag 10 ++ tag 1)).isNone
#guard (setBook (tag 10 ++ tag 1) [dirty sink 121]).isNone
#guard (setBook (tag 10 ++ tag 1) [tok 19 20 13 0]).isNone

private def token := {a 0 with key := tokenProgram}
private def shutdown (h dest : Account) :=
  dispatch [vault,cfg,a 7,h,dest,token] (tag 11)
#guard calls (shutdown holding su) == some [tag 3 ++ le 5 8]
#guard calls (shutdown savings su) == some []
#guard (shutdown holding ce).isNone && (shutdown su holding).isNone

private def pair (coin quote : Nat) := le coin 16 ++ le quote 16
private def src := tok 12 11 1 105
private def dest := tok 14 11 13 0
private def place (coin quote : Nat) (d : ByteArray := bookBytes)
    (extra : List Account := []) (now : UInt64 := 100) (fromCoin : Account := src) :=
  dispatch ([sig 11,cfg,owned 8 d,a 9,ce,fromCoin,dest,a 1,a 13,token] ++ extra)
    (tag 7 ++ pair coin quote) now
private def transfer (n : Nat) := tag 3 ++ le n 8
private def fee := tag 8 ++ le 5 8
private def bid := tag 1 ++ tag 0 ++ k 11 ++ k 14 ++ k 12 ++ pair 100 50 ++
  zeros 32 ++ le 100 8 ++ le 115 8
private def placed := edit bookBytes 300 bid

#guard written (place 100 50) == some placed
#guard calls (place 100 50) == some [fee,transfer 100]
#guard readSlot placed current 0 == some ⟨1,0,k 11,k 14,k 12,100,50,0,0,100,115⟩
#guard (place 100 50 placed).isNone && (place 100 50 (edit bookBytes 478 bid)).isNone
#guard (place 100 50 bookBytes [] 114).isSome && (place 100 50 bookBytes [] 115).isNone
#guard (place 0 50).isNone && (place 100 0).isNone && (place 100 (2^64)).isNone
#guard (place 101 50).isNone && (place 1 1 (edit bookBytes 248 (tag 1))).isNone
#guard (place 1 1 bookBytes [] 100 (tok 31 11 1 105)).isNone
#guard (place max64 1 bookBytes [] 100 (tok 12 11 1 max64)).isNone
#guard exitLayouts.all (fun l => (place 1 1 (legacy l)).isNone)

-- Match equal rates exactly. Ties for last place keep the first weakest slot.
private def full := (List.range 32).foldl (fun d i =>
  let rate := if i == 7 || i == 31 then 5 else 6
  d ++ edit (edit bid 2 (k (100+i))) 98 (pair rate 1)) head
private def evictee := tok 55 107 1 0
#guard (place 10 2 full [evictee]).isNone && (place 4 1 full [evictee]).isNone
#guard (place 11 2 full).isNone && (place 11 2 full [dirty evictee 72]).isNone
#guard (place 11 2 full [tok 55 131 1 0]).isNone
#guard calls (place 11 2 full [evictee]) == some [transfer 5,fee,transfer 11]
#guard written (place 11 2 full [evictee]) ==
  some (edit full (300 + 7*178) (edit bid 98 (pair 11 2)))

private def cancel (d body : ByteArray) (now : UInt64) (config : Account := cfg)
    (coin : Account := src) :=
  dispatch [sig 11,config,owned 8 d,a 9,ce,coin,token] (tag 13 ++ body) now
private def cancelBody := tag 0 ++ le 100 8 ++ le 115 8 ++ pair 100 50
#guard (cancel placed cancelBody 129).isNone
#guard written (cancel placed cancelBody 130) == some bookBytes
#guard calls (cancel placed cancelBody 130) == some [transfer 100]
#guard (cancel placed (tag 0) 130).isNone && (cancel placed (edit cancelBody 0 (tag 32)) 130).isNone
#guard [1,9,17,33].all (fun i => (cancel placed (edit cancelBody i (tag 0)) 130).isNone)
#guard (cancel (edit placed 240 (le 150 8)) cancelBody 125).isNone
#guard (cancel (edit placed 232 (le (2^63) 8)) cancelBody 0xffffffffffffffff).isNone
#guard (cancel placed cancelBody 130 cfg (dirty src 129)).isNone
#guard (cancel placed cancelBody 130 cfg (tok 55 11 1 0)).isSome

private def release (d : ByteArray) (i : Nat) (now : UInt64) (config : Account := cfg)
    (recipient : Account := dest) :=
  dispatch [sig 111,config,owned 8 d,a 9,su,ce,recipient,src,token] (tag 9 ++ tag i) now
private def due := edit (edit bid 1 (tag 1)) 130 (pair 32 4)
private def settled := edit (edit bookBytes 248 (tag 1)) 300 due
#guard (release placed 0 150).isNone && (cancel settled cancelBody 150).isNone
#guard calls (release settled 0 150) == some [transfer 32,transfer 4]
#guard written (release settled 0 150) == some (edit bookBytes 240 (le 165 8))
#guard written (release settled 0 0xffffffffffffffff) == some (edit bookBytes 240 (le max64 8))
#guard written (release (edit settled 478 due) 0 150) ==
  some (edit (edit bookBytes 248 (tag 1)) 478 due)
#guard (release settled 0 150 cfg (tok 33 11 13 0)).isSome
#guard (release settled 0 150 cfg (tok 33 10 13 0)).isNone
#guard (release settled 0 150 cfg (dirty dest 121)).isNone
#guard (release (edit settled 430 (le (2^64) 16)) 0 150).isNone
#guard (release settled 32 150).isNone && (release settled 0 150 (owned 6 (zeros 200))).isNone

private def agedConfig := owned 6 old200
#guard (current :: exitLayouts).all fun l =>
  let o := l.slotOff 31
  let d := edit (legacy l) o (trim bid l.slotSize)
  let exact := edit cancelBody 0 (tag 31)
  let body := if l.hasCancelClock then exact else tag 31
  let wrong := if l.hasCancelClock then tag 31 else exact
  let now := if l.hasCancelClock then 130 else 0
  written (cancel d body now agedConfig) == some (legacy l) &&
    (cancel d wrong now agedConfig).isNone
#guard (current :: exitLayouts).all fun l =>
  let d := edit (edit (legacy l) 248 (tag 1)) (l.slotOff 31) (trim due l.slotSize)
  written (release d 31 150 agedConfig) == some (edit (legacy l) 240 (le 165 8))
#guard (dispatch [] ByteArray.empty).isNone && (dispatch [] (tag 1)).isNone

-- Synthetic engine layout. The original v16 header and fee offset are fixed.
private def marketBytes := le 0x5045524356313600 8 ++ le 16 2 ++ tag 1 ++ zeros 133 ++
  le 30 8 ++ zeros (464-152) ++ le 2 4 ++ le 3 4 ++ zeros (128+512-8) ++ le 77 8
private def slab := {w 2 with owner := k 3, data := marketBytes}
private def admin := [vault,cfg,a 7,slab,a 3]
private def policy (bps : Nat) := tag 18 ++ le bps 8 ++ zeros 8
private def restart (id : Nat) := tag 21 ++ le 100 8 ++ le 1500 8 ++ le id 8

#guard calls (dispatch admin (policy 29)) ==
  some [tag 55 ++ le 29 8,tag 51 ++ zeros 6,tag 51 ++ le 1 2 ++ zeros 4]
#guard (dispatch admin (policy 30)).isSome && (dispatch admin (policy 31)).isNone
#guard [9,11,13,15].all fun i => (dispatch admin (edit (policy 30) i (tag 1))).isNone
#guard (dispatch (admin ++ [a 30]) (policy 0)).isNone
#guard (dispatch [vault,cfg,a 8,slab,a 3] (policy 0)).isNone
#guard (processInstruction {rt with executable := fun _ => false} 100 admin (policy 0)).isNone
#guard calls (dispatch admin (restart 77)) == some [tag 69 ++ zeros 2 ++ le 100 8 ++ le 1500 8]
#guard (dispatch admin (restart 76)).isNone && (dispatch admin (restart 0)).isNone
#guard (processInstruction {rt with assetLayout := none} 100 admin (restart 77)).isNone
#guard (dispatch (admin ++ [a 3]) (restart 77)).isNone
#guard (dispatch [vault,cfg,a 7,{slab with owner := k 33},a 3] (restart 77)).isNone
#guard ((dispatch admin (restart 77)).bind (·.calls.head?)).map (·.signerSeeds) ==
  some ["market-0-twap".toUTF8,k 6,tag 251]

end DecisionGov.TwapWireTests
