import DecisionGov.PoolExit

/-! Synthetic engine offsets, real wrapper bytes and independently calculated
    solders PDA vectors. These tests check plans without invoking any programs. -/
set_option autoImplicit false
namespace DecisionGov.PoolExitTests
open PoolExit SubledgerWire MetaWire
open PoolFlow (Info Plan)

private def program := 0xdc2e1eedaa10b7d1f35a42eb10391c23d5b9d35445936104d8faa206
private def poolKey := 0x16252d5c3f1bd84f758eba46b3c537b09f27cd4015497eccdb915d02cf34aa36
private def positionKey := 0x33fb15eeb76564bec8211c0db21ce7bd02396e0c6a220e81932c6b5fb1de8678
private def oldKey := 0x38e017513d876488d298a61e2c1017687a3853e4584a41af2c36b2edc4d0f9fc
private def oldPos := 0xfa07f6d802b88944075b11c195d0ecedf2ea37ea24502740f7a63883b3aaa612
private def vote := 0x5091aef2e46f54871951aa4d4cf77ffd3604da40b210d81b0bcffae580acb23b
private def auth := 0x172ee0a9e71658a70498e3e8e018c2c33f424caf9cac6388336311067e78bcb4
private def vault := 0xcfb1fff3599b6fdb4d7ce2e29059ef2cf78529e4f13ca8eb89b6402060c69a3c
private def b (x : Nat) := le x 1
private def u (x : Nat) := le x 8
private def k (x : Nat) := le x 32
private def seeds := ["subledger_pool".toUTF8,k 1,u 0,k 2,k 3,k 4,b 0,b 0,u 600,u 100,u 1000]
private def find : FindPda := fun id s =>
  if id == program && s == seeds then some (poolKey,254)
  else if id == program && s == ["subledger_pool".toUTF8,k 1,u 17] then some (oldKey,255)
  else if id == program && s == ["subledger_position".toUTF8,k oldKey,k 7] then some (oldPos,255)
  else if id == program && s == ["subledger_position".toUTF8,k poolKey,k 7] then some (positionKey,255)
  else if id == 3 && s == ["vault".toUTF8,k 2] then some (auth,254)
  else none
private def r : Runtime := {
  env := ⟨program,find,777,fun _ => 0⟩
  executable := fun id => [genesisVote,controllerProgram,twapProgram].contains id
  slots := ⟨128,1024,0,4⟩
  insurance := ⟨64,80,96,⟨⟨16,32,48⟩,⟨64,80,96⟩⟩,1000⟩
  sides := ⟨⟨176,208,240,272,304,336,368,400,416,432,440⟩,
            ⟨192,224,256,288,320,352,384,408,424,433,448⟩⟩
  mode := 16, capital := 24, portfolios := 40 }

private def key (n : Nat) : Info := {key := n,owner := 0,data := .empty}
private def w (n : Nat) : Info := {key n with writable := true}
private def signer (n : Nat) : Info := {key n with signer := true}
private def token (n owner : Nat) : Info := {w n with
  owner := splToken, data := k 1 ++ k owner ++ u 0 ++ le 0 36 ++ b 1 ++ le 0 56}
private def put (d : ByteArray) (off width value : Nat) :=
  d.extract 0 off ++ le value width ++ d.extract (off+width) d.size
private def change (a : Info) (off width value : Nat) : Info :=
  {a with data := put a.data off width value}
private def wrapper := 464 + 128
private def engine := wrapper + 512
private def slab (mode amount : Nat) : Info := Id.run do
  let mut d := le 0x5045524356313600 8 ++ le 16 2 ++ b 1 ++ le 0 5 ++
    ByteArray.mk (Array.replicate (engine + 512 - 16) 0)
  for (off,width,value) in [(464,4,1),(468,4,1),(480,1,mode),(528,16,amount),(544,16,amount),
    (wrapper+24,32,poolKey),(wrapper+56,32,poolKey),(engine+16,16,amount/2),
    (engine+64,16,amount-amount/2)] do
    d := put d off width value
  return {w 2 with owner := 3,data := d}
private def p : Pool := {
  mint := 1, assetId := 0, vault, outstandingPrincipal := 100, policy := 0, domain := 0, bump := 254
  marketSlab := 2, percolatorProgram := 3, voteAuthority := vote, coinMint := 4, totalShares := 100000000
  depositDeadlineSlot := 700, depositWindowSlots := 600, depositStartSlot := 100, bootstrapDelaySlots := 1000}
private def q : Position := {
  pool := poolKey,owner := 7,principal := 100,startSlot := 110,shares := 100000000}
private def pool (x : Pool) : Info :=
  {w poolKey with owner := program,data := (x.serialize (le 0 272)).getD .empty}
private def pos (x : Position) : Info :=
  {w positionKey with owner := program,data := (x.serialize (le 0 120)).getD .empty}
private def args (market : Info) := [signer 7,pool p,pos q,token 8 7,token 9 poolKey,
  market,w vault,key auth,key 3,key splToken]
private def live := args (slab 0 100)
private def run := processInstruction r
private def request (n : Nat) := b 5 ++ u n
private def partialExit := run live (request 20)
private def full := run live (b 13 ++ u 100 ++ u 110)
private def returned (plan : Option Plan) : Option Position := do
  Position.deserialize (← (← plan).writes[1]?).data
private def updated (plan : Option Plan) : Option Pool := do
  Pool.deserialize (← (← plan).writes[0]?).data
private def payloads (plan : Option Plan) := plan.map fun z => z.calls.map (·.data)

-- 50/50 inventory. The gross debit of 60 takes 50 long and 10 short.
-- Recrediting 40 long leaves 40/40 after the owner's 20-unit transfer.
#guard payloads partialExit == some [le 57 3 ++ le 60 16,le 56 3 ++ le 40 16,b 3 ++ u 20]
#guard partialExit.any fun z => z.calls.all (fun c => c.seeds == seeds ++ [b 254]) &&
  z.calls.map (·.program) == [3,3,splToken] &&
  z.calls.map (fun c => c.metas.map (·.key)) ==
    [[poolKey,2,9,vault,auth,splToken],[poolKey,2,9,vault,splToken],[9,8,poolKey]]
#guard (returned partialExit).any fun x =>
  x.principal == 80 && x.shares == 80000000 && !x.withdrawn && x.withdrawnAmount == 20
#guard (updated partialExit).any fun x => x.outstandingPrincipal == 80 && x.totalShares == 80000000
#guard full.isSome && full == run live (request 100)
#guard (returned full).any fun x => x.withdrawn && x.principal == 0 && x.shares == 0
#guard (updated full).any Pool.ownerClaimsCleared
#guard (run live (b 13 ++ u 100 ++ u 111)).isNone && (run live (b 13 ++ u 90 ++ u 110)).isNone
#guard (run live (request 0)).isNone && (run live (request 101)).isNone
#guard (run (live ++ [key 13]) (request 20)) == partialExit
#guard (run (live.set 0 (key 7)) (request 100)).isNone
#guard (run (live.set 2 (pos {q with voteLocked := true})) (request 10)).isNone
#guard (run (live.set 2 {pos q with key := 9}) (request 10)).isNone
#guard (run (live.set 3 (token 8 12)) (request 10)).isNone
#guard (run (live.set 4 (token 9 7)) (request 10)).isNone
#guard (run (live.set 7 (key 12)) (request 10)).isNone
#guard (run (args (change (slab 0 100) (engine+176) 16 1)) (request 20)).isNone
private def splitRoles := args (change (slab 0 100) (wrapper+24) 32 12)
#guard (run splitRoles (request 20)).isNone && (run splitRoles (request 100)).isSome
private def impaired := run (args (slab 0 40)) (request 100)
#guard (returned impaired).any fun x => x.withdrawnAmount == 40 && x.withdrawn
#guard payloads (run (args (slab 0 0)) (request 100)) == some []
#guard (run (args (change (slab 0 0) (wrapper+56) 32 12)) (request 100)).isNone
#guard payloads (run (live.set 1 (pool {p with shareGeneration := 1})) (request 100)) == some []
#guard (returned (run (live.set 2 (pos {q with withdrawnAmount := 2^64-5})) (request 20))).any
  (fun x => x.withdrawnAmount == 2^64-1)

private def terminal (d : Info) :=
  ((args d).set 0 (key 7)).set 2 (pos {q with voteLocked := true}) ++
    [w vote,w 33,w 34,key genesisVote]
private def resolved := terminal (slab 1 40)
private def finalExit := run resolved (b 12)
#guard payloads finalExit == some [b 7,le 57 3 ++ le 40 16,b 3 ++ u 40]
#guard finalExit.any fun z => z.calls[0]?.any fun c =>
  c.program == genesisVote && c.metas.map (·.key) == [poolKey,vote,7,33,34] &&
  c.metas.map (·.signer) == [true,false,false,false,false]
#guard (returned finalExit).any fun x => x.terminalReturned && !x.voteLocked &&
  x.withdrawn && x.withdrawnAmount == 100 && x.terminalReturnSlot == some 777
#guard payloads (run (terminal (slab 1 0)) (b 12)) == some [b 7]
#guard (run (terminal (slab 0 40)) (b 12)).isNone
#guard (run (terminal (change (slab 1 40) 488 16 1)) (b 12)).isNone
#guard (run (resolved ++ [key 1]) (b 12)).isNone && (run resolved (b 12 ++ b 0)).isNone
#guard [72,129].all fun off =>
  (run (resolved.set 3 (change (token 8 7) off 4 1)) (b 12)).isNone
#guard (run (resolved.set 10 (w 1)) (b 12)).isNone

private def hand := [signer 10,pool p,w 11,key 12,w 2,key 3,key twapProgram]
private def backing := [pool p,key 10,key 11,w 2,w 12,w 13,w vault,key auth,w 14,w 15,
  key 3,key controllerProgram,key splToken]
#guard payloads (run hand (b 8)) == some [b 15 ++ le 100 16]
#guard (run hand (b 8)).any fun z => z.calls[0]?.any fun c =>
  c.program == twapProgram && c.metas.map (·.signer) == [true,true,false,false,false,false]
#guard (run (hand.set 0 (key 10)) (b 8)).any fun z => z.calls[0]?.any fun c =>
  c.metas.map (·.signer) == [false,true,false,false,false,false]
#guard (run backing (b 9)).any fun z => z.calls[0]?.any fun c =>
  c.program == controllerProgram && c.data == b 7 && c.seeds == seeds ++ [b 254] &&
  c.metas.map (·.key) == [10,11,poolKey,2,12,13,vault,auth,14,15,3,splToken]
#guard (run (hand ++ [w 9]) (b 8)).isNone && (run (backing ++ [w 9]) (b 9)).isNone
#guard (run (hand.set 4 (w 19)) (b 8)).isNone && (run (backing.set 10 (key 9)) (b 9)).isNone
#guard [(hand,8),(backing,9),(resolved,12)].all fun (xs,n) =>
  (processInstruction {r with executable := fun _ => false} xs (b n)).isNone

-- Historical asset metadata remains part of the address. Payout uses asset 0.
private def oldPool (outstanding : Nat) : Info :=
  let x := {p with assetId := 17, policy := 1, bump := 255, outstandingPrincipal := outstanding}
  {w oldKey with owner := program,data := (x.serialize (le 0 160)).getD .empty}
private def oldPosition : Info :=
  let x := {q with pool := oldKey}
  {w oldPos with owner := program,data := (x.serialize (le 0 96)).getD .empty}
private def oldAccounts := [signer 7,oldPool 100,oldPosition,token 8 7,token 9 oldKey,
  change (slab 1 150) (wrapper+56) 32 oldKey,w vault,key auth,key 3,key splToken]
#guard payloads (run oldAccounts (request 40)) == some [le 57 3 ++ le 60 16,b 3 ++ u 60]
#guard (run (hand.set 1 (oldPool 100)) (b 8)).isNone
#guard payloads (run (hand.set 1 (oldPool 0)) (b 8)) == some [b 15 ++ le 0 16]

private def enter (slot : UInt64) (xs : List Info) (amount : Nat) :=
  let e := {r.env with slot, rent := fun _ => 240}
  processInstruction {r with env := e} xs (b 4 ++ u amount)
private def depositArgs (a x : Info) (amount : Nat) :=
  [⟨(key 7).toAccount,true,true,0⟩,a,x,change (token 8 7) 64 8 500,token 9 poolKey,
   slab 0 amount,w vault,key 3,key splToken,key 0]
private def fresh := depositArgs (pool {p with outstandingPrincipal := 0,totalShares := 0})
  {w positionKey with lamports := 10} 0
private def entered := enter 100 fresh 100
#guard payloads entered == some [le 2 4 ++ u 230,le 8 4 ++ u 120,le 1 4 ++ k program,
  b 3 ++ u 100,le 56 3 ++ le 50 16,b 56 ++ le 1 2 ++ le 50 16]
#guard entered.any fun z =>
  z.calls[1]?.any (fun c => c.seeds == ["subledger_position".toUTF8,k poolKey,k 7,b 255]) &&
  z.calls[3]?.any (fun c => c.seeds.isEmpty && c.metas.map (·.key) == [8,9,7]) &&
  z.calls[5]?.any (fun c => c.seeds == seeds ++ [b 254] &&
    c.metas.map (·.key) == [poolKey,2,9,vault,splToken])
#guard updated entered == some p && returned entered == some {q with startSlot := 100}
private def roundTrip : Option Plan := do
  let a ← updated entered
  let x ← returned entered
  run ((live.set 1 (pool a)).set 2 (pos x)) (b 13 ++ u 100 ++ u 100)
#guard (returned roundTrip).any fun x => x.withdrawn && x.withdrawnAmount == 100
#guard (enter 99 fresh 100).isNone && (enter 699 fresh 100).isSome && (enter 700 fresh 100).isNone
#guard (enter 120 fresh 0).isNone && (enter 120 (fresh.set 0 (key 7)) 1).isNone
#guard (enter 120 (fresh.set 4 (token 9 7)) 1).isNone && (enter 120 (fresh.set 2 (w 12)) 1).isNone
#guard (enter 120 (fresh.set 1 (oldPool 100)) 1).isNone
private def topUp := enter 200 (depositArgs (pool p) (pos {q with voteLocked := true}) 120) 3
#guard payloads topUp == some [b 3 ++ u 3,le 56 3 ++ le 1 16,b 56 ++ le 1 2 ++ le 2 16]
#guard (returned topUp).any fun x => x.voteLocked && x.startSlot == 200 &&
  x.shares == 103000000 && x.principal == 103
private def recap := enter 300 (depositArgs (pool p) (pos q) 0) 20
#guard (updated recap).any fun x =>
  x.shareGeneration == 1 && x.totalShares == 20000000 && x.outstandingPrincipal == 120
#guard (returned recap).any fun x =>
  x.shareGeneration == 1 && x.shares == 20000000 && x.principal == 120 && x.startSlot == 300

end DecisionGov.PoolExitTests
