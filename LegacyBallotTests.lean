import DecisionGov.LegacyBallot

set_option autoImplicit false
namespace DecisionGov.LegacyBallotTests
open MetaWire LegacyVote LegacyBallot

private def k (n : Nat) := le n 32
private def blank (id : Nat) : Account := ⟨k id,k 0,ByteArray.empty,false,true⟩
private def actor : Account := {blank 8 with signer := true}
private def mint := blank 1
private def sub := blank 4
private def system := blank 0
private def dist := {system with key := distributionProgram}
private def schedule := le 30 8 ++ le 100 8
private def seeds := governanceSeeds mint.key (k 5) 30 100
private def rt : Runtime := ⟨k 3, fun prog s =>
  if prog == k 4 && s == subPositionSeeds (k 5) actor.key then (k 10,42)
  else if prog != k 3 then (k 99,0)
  else if s == seeds then (k 2,42)
  else if s == proposalSeeds (k 2) (k 7) then (k 6,43)
  else if s == ballotSeeds (k 2) actor.key then (k 9,44)
  else (k 99,0)⟩
private def pool (live : Nat) : Account :=
  let d := "SUBPOOL1".toUTF8 ++ le 0 72 ++ le live 8 ++ le 0 72 ++ k 2 ++ le 0 48 ++
    le 110 8 ++ le 10 8 ++ schedule.extract 8 16 ++ schedule.extract 0 8
  ⟨k 5,k 4,d,false,false⟩
private def pos (amount : Nat) : Account :=
  ⟨k 10,k 4,"SUBPOS01".toUTF8 ++ k 5 ++ k 8 ++ le amount 8 ++ le 0 17,false,true⟩
private def dc : Account :=
  ⟨k 11,dist.key,"DISTCFG1".toUTF8 ++ k 1 ++ k 20 ++ k 2 ++ le 100 8 ++ le 1000 8,false,true⟩
private def header (cap count total : Nat) : Account :=
  ⟨k 7,dist.key,"DISTPRP1".toUTF8 ++ k 11 ++ le 1 8 ++ actor.key ++ le cap 4 ++ le count 4 ++
    le total 8,false,true⟩
private def dp := header 2 2 1000
private def written (plan : Option Plan) (i : Nat) :=
  ((plan.bind fun p => p.writes[i]?).getD (blank 99))
private def call (plan : Option Plan) := plan.bind (·.cpi)
private def encoded (layout : Layout) (values : List Nat) :=
  (serialize layout values).getD ByteArray.empty
private def edit (a : Account) (off n len : Nat) :=
  { a with data := a.data.extract 0 off ++ le n len ++ a.data.extract (off+len) a.data.size }

private def initAt (slot : UInt64) (program : Account := dist) (config : Account := dc)
    (s : Account := pool 100) :=
  initConfig rt slot [actor,mint,blank 2,program,config,sub,s,blank 12,system] schedule
private def initPlan := initAt 100
private def cfg := written initPlan 0
#guard cfg.owner == rt.program && cfg.data.size == 264 && (validateConfigIdentity rt cfg).isSome
#guard (initPlan.bind (·.creation)).any fun x => x.bytes == 264 && x.signerSeeds == seeds ++ [le 42 1]
#guard (initAt 129).isSome && (initAt 130).isNone
#guard (initAt 100 (blank 40) {dc with owner := k 40}).isNone
#guard (initAt 100 dist (edit dc 72 1 32)).isNone
#guard (initAt 100 dist dc (edit (pool 100) 160 1 32)).isNone
private def register (d : Account) (signer : Account := actor) :=
  registerProposal rt [signer,cfg,blank 6,d,dc,system]
private def proposal := written (register dp) 0
#guard proposal.data == encoded .proposal [2,7,0,0,0,2,1000]
#guard (register dp {actor with signer := false}).isNone
#guard (register dp {actor with key := k 19}).isNone
#guard (register (header 0 0 1000)).isNone && (register (header 2 1 1000)).isNone
#guard (register (header 2 2 999)).isNone && (register (edit dp 8 9 32)).isNone

private def back (nonce amount : Nat) := le 1 1 ++ le nonce 8 ++ le amount 8
private def retract (nonce : Nat) := le 2 1 ++ le nonce 8
private def act (slot : UInt64) (c b p : Account) (amount : Nat) (data : ByteArray)
    (voter : Account := actor) :=
  vote rt slot [voter,c,b,p,pos amount,pool 100,system,sub] data
private def first := act 129 cfg (blank 9) proposal 60 (back 0 60)
private def c1 := written first 0
private def b1 := written first 1
private def p1 := written first 2
#guard b1.data == encoded .ballot [8,6,60,60,0]
#guard p1.data == encoded .proposal [2,7,60,60,0,2,1000]
#guard (word c1.data 200 8,word c1.data 208 16,word c1.data 224 8) == (some 60,some 60,some 100)
#guard (call first).any fun x => x.data.data == #[6,1] && x.program == sub.key &&
  x.accounts == [(k 2,true,false),(k 5,false,false),(k 10,false,true),(k 8,true,false)] &&
  x.signerSeeds == seeds ++ [le 42 1]
#guard first.any fun x => x.creation.isSome && (commit x false).isEmpty
#guard (act 130 cfg (blank 9) proposal 60 (back 0 60)).isNone
#guard (act 129 cfg (blank 9) proposal 61 (back 0 60)).isNone
#guard (act 129 cfg (blank 9) proposal 0 (back 0 0)).isNone
#guard (act 129 cfg (blank 9) proposal 60 (back 0 60) {actor with signer := false}).isNone
#guard (act 129 cfg (blank 9) proposal 60 (retract 0)).isNone
#guard (act 129 c1 b1 {p1 with key := k 17} 60 (back 0 60)).isNone
#guard (act 129 c1 b1 (edit p1 72 59 16) 60 (back 0 60)).isNone
#guard (act 129 (edit c1 200 (2^64-1) 8) b1 p1 61 (back 0 61)).isNone
#guard (act 129 (edit c1 208 (2^128-1) 16) b1 p1 61 (back 0 61)).isNone
#guard (act 129 c1 (edit b1 96 (2^64-1) 8) p1 60 (retract (2^64-1))).isNone

-- Refresh replaces the prior contribution. The predecessor retract wire
-- remains valid only for a live ballot with nonce zero.
private def refresh := act 129 c1 b1 p1 65 (back 0 65)
private def c2 := written refresh 0
private def b2 := written refresh 1
private def p2 := written refresh 2
#guard refresh.any fun x => x.creation.isNone
#guard b2.data == encoded .ballot [8,6,65,65,1] && p2.data == encoded .proposal [2,7,65,65,0,2,1000]
#guard (act 129 c2 b2 p2 65 (back 0 65)).isNone
#guard (act 129 c2 b2 p2 65 (le 2 1)).isNone
#guard (act 129 c1 b1 p1 60 (le 2 1)).isSome
#guard (written (act 129 c2 b2 p2 65 (retract 1)) 1).data == encoded .ballot [8,0,0,0,2]

private def fire (slot : UInt64) (live : Nat) (p : Account := p1) (c : Account := c1)
    (d : Account := dp) :=
  trigger rt slot [actor,c,p,dist,dc,d,pool live]
private def winner := fire 130 119
private def sealedC := written winner 0
private def sealedP := written winner 1
#guard (fire 129 100).isNone && (fire 139 100).isSome && (fire 140 100).isNone
#guard (fire 130 120).isNone && (fire 130 121).isNone
#guard (fire 130 100 (edit p1 88 30 8)).isNone
#guard (fire 130 100 (edit p1 72 0 16)).isSome
#guard (fire 130 100 p1 (edit c1 258 1 1)).isNone
#guard (fire 130 100 p1 c1 (header 3 3 1000)).isNone
#guard (fire 130 100 p1 c1 (header 2 2 999)).isNone
#guard (assertExecuted rt [sealedC,sealedP]).isSome && word sealedC.data 224 8 == some 100
#guard (call winner).any fun x => x.program == dist.key && x.data.data == #[3] &&
  x.accounts == [(k 2,true,false),(k 11,false,true),(k 7,false,true)]
#guard (fire 130 100 sealedP sealedC).isNone && (fire 130 100 p1 sealedC).isNone
private def exitPlan := act 1000 sealedC b1 sealedP 60 (retract 0)
#guard (call exitPlan).any (fun x => x.data.data == #[6,0])
#guard (written exitPlan 1).data == encoded .ballot [8,0,0,0,1]
#guard (written exitPlan 2).data == encoded .proposal [2,7,0,0,1,2,1000]
#guard (assertExecuted rt [written exitPlan 0,written exitPlan 2]).isSome

private def dispatch := processInstruction rt
private def setup := dispatch 100 [actor,mint,blank 2,dist,dc,sub,pool 100,blank 12,system]
  (le 0 1 ++ schedule)
private def readOnly (p : Option Plan) :=
  p.any fun x => x.writes.isEmpty && x.creation.isNone && x.cpi.isNone
#guard written setup 0 == cfg
#guard written (dispatch 100 [actor,cfg,blank 6,dp,dc,system] (le 2 2)) 0 == proposal
#guard written (dispatch 129 [actor,cfg,blank 9,proposal,pos 60,pool 100,system,sub]
  (le 3 1 ++ back 0 60)) 1 == b1
#guard written (dispatch 130 [actor,c1,p1,dist,dc,dp,pool 119] (le 4 1)) 1 == sealedP
#guard readOnly (dispatch 130 [sealedC,sealedP] (le 5 1))
#guard readOnly (dispatch 130 [cfg,pool 100] (le 6 1))
#guard (dispatch 130 [cfg,pool 100] (le 6 2)).isNone
#guard (dispatch 130 [sealedC,sealedP,actor] (le 5 1)).isNone
#guard (dispatch 130 [] ByteArray.empty).isNone && (dispatch 130 [] (le 1 1)).isNone
private def signedPool := {pool 100 with signer := true}
private def retirement := dispatch 130 [signedPool,sealedC,actor,b1,sealedP] (le 7 1)
#guard retirement.any fun p => p.writes.length == 3 && p.cpi.isNone
#guard (written retirement 1).data == encoded .ballot [8,0,0,0,0]
#guard (dispatch 140 [signedPool,cfg,actor,blank 9,blank 6] (le 7 1)).any
  (fun p => p.writes.length == 1 && (p.writes.head?.map (·.key)) == some cfg.key)

-- Synthetic rent quote of 1,000 for this config. Overfunding never
-- triggers a transfer out of the address.
private def ops (balance : UInt64) : List Call := Id.run do
  let some creation := setup.bind (·.creation) | return []
  return createPda creation (fun n => if n == 264 then 1000 else 0) balance
private def allocateAssign : List Call :=
  [⟨k 0,[(k 2,true,true)],le 8 4 ++ le 264 8,seeds ++ [le 42 1]⟩,
   ⟨k 0,[(k 2,true,true)],le 1 4 ++ k 3,seeds ++ [le 42 1]⟩]
#guard ops 1000 == allocateAssign && ops 1001 == allocateAssign
#guard ops 999 == (⟨k 0,[(k 8,true,true),(k 2,false,true)],le 2 4 ++ le 1 8,[]⟩ :: allocateAssign)
#guard (ops 0).head?.map (·.data) == some (le 2 4 ++ le 1000 8)

end DecisionGov.LegacyBallotTests
