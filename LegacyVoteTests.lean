import DecisionGov.LegacyVote

set_option autoImplicit false
namespace DecisionGov.LegacyVoteTests
open LegacyVote MetaWire

private def k (n : Nat) := le n 32
private def byCoin := ["gv_config".toUTF8,k 1]
private def byPool := byCoin ++ [k 5]
-- A finite PDA test double. Unknown program/seed combinations have no fixture.
private def rt : Runtime := ⟨k 3, fun program seeds =>
  if program == k 4 && seeds == subPositionSeeds (k 5) (k 8) then (k 10, 42)
  else if program != k 3 then (k 99,0)
  else if seeds == governanceSeeds (k 1) (k 5) 30 100 then (k 2,42)
  else if seeds == proposalSeeds (k 2) (k 7) then (k 6,42)
  else if seeds == byCoin then (k 11,42)
  else if seeds == byPool then (k 12,42)
  else if [2,11,12].any (fun n => seeds == ballotSeeds (k n) (k 8)) then (k 9,42)
  else (k 99,0)⟩

private def wire (layout : Layout) (fields : List Nat) :=
  (serialize layout fields).getD ByteArray.empty
private def weight : Nat := 2^80 + 4
private def config (executed fallback : Nat) (voted : Nat := 80) (cast : Nat := weight + 7) :
    Account :=
  ⟨k 2,k 3,wire .vote [1,21,22,4,5,0,voted,cast,90,42,130,30,100,executed,fallback],false,true⟩
private def cfg := config 0 0
private def prop (executed : Nat) (backed : Nat := 50) (support : Nat := weight + 3) : Account :=
  ⟨k 6,k 3,wire .proposal [2,7,support,backed,executed,11,450],false,true⟩
private def owner : Account := { key := k 8, owner := k 0 }
private def pool : Account :=
  ⟨k 5,k 4,"SUBPOOL1".toUTF8 ++ le 0 232 ++ le 110 8 ++ le 10 8 ++ le 100 8 ++ le 30 8,true,false⟩
private def ballot : Account := ⟨k 9,k 3,wire .ballot [8,6,weight,40,15],false,true⟩
private def absent : Account := {key := k 9, owner := k 0}
private def cleared := wire .ballot [8,0,0,0,15]

-- Only the specific authenticated proposal proves execution.
#guard (assertExecuted rt [cfg,prop 1]).isSome
#guard (assertExecuted rt [config 1 0,prop 0]).isNone
#guard (assertExecuted rt [cfg,{ prop 1 with key := k 12 }]).isNone
#guard (assertExecuted rt [cfg,{ prop 1 with owner := k 12 }]).isNone
#guard (assertExecuted rt [cfg,prop 1,owner]).isNone
#guard (assertExecuted rt [cfg,prop 1] (le 0 1)).isNone
#guard (assertBootstrapEnded rt 129 [cfg,pool]).isNone
#guard (assertBootstrapEnded rt 130 [cfg,{ pool with signer := false, data := ByteArray.empty }]).isSome
#guard (assertBootstrapEnded rt 130 [cfg,{ pool with owner := k 1 }]).isNone
#guard (assertBootstrapEnded rt 130 [{ cfg with key := k 12 },pool]).isNone
#guard (assertBootstrapEnded rt 130 [cfg,pool] (le 0 1)).isNone

private def retire (now : UInt64) (c b p : Account) (s : Account := pool) :=
  retireTerminalBallot rt now [s,c,owner,b,p]
private def retired (e f done : Nat) : Retirement :=
  ⟨(config e f 40 7).data, cleared, (prop done 10 3).data⟩
-- A pool-signed terminal retirement never needs the absent voter to sign.
#guard (retire 129 cfg ballot (prop 1)).isNone
#guard retire 130 cfg ballot (prop 1) == some (retired 1 0 1)
#guard retire 130 (config 1 0) ballot (prop 0) == some (retired 1 0 0)
#guard (retire 139 cfg ballot (prop 0)).isNone
#guard retire 140 cfg ballot (prop 0) == some (retired 0 1 0)
#guard retire 141 (config 0 1) ballot (prop 1) == some (retired 1 0 1)
#guard (retire 140 cfg ballot (prop 0) { pool with signer := false }).isNone
#guard (retire 140 cfg ballot (prop 0) { pool with key := k 1 }).isNone
#guard (retire 140 cfg ballot (prop 1) { pool with data := ByteArray.empty }).isNone
#guard (retire 140 { cfg with writable := false } ballot (prop 1)).isNone
#guard (retire 140 cfg { ballot with writable := false } (prop 1)).isNone
#guard (retire 140 cfg ballot { prop 0 with writable := false }).isNone
#guard (retire 140 cfg ballot { prop 1 with key := k 12 }).isNone
#guard (retire 140 cfg ballot (prop 0 39)).isNone
#guard (retire 140 cfg ballot (prop 0 40 (weight-1))).isNone
#guard (retire 140 (config 0 0 39) ballot (prop 1)).isNone
#guard (retire 140 (config 0 0 80 (weight-1)) ballot (prop 1)).isNone
-- A placeholder proposal supplies no execution evidence without a live ballot.
#guard (retire 139 cfg absent (prop 1)).isNone
#guard retire 140 cfg absent owner == some ⟨(config 0 1).data,ByteArray.empty,owner.data⟩
#guard (retire 140 cfg { absent with owner := k 3 } owner).isNone
#guard retire 141 (config 0 1 40 7) { ballot with data := cleared, writable := false } (prop 0 10 3)
  == some (retired 0 1 0)

private def position : Account :=
  ⟨k 10,k 4,"SUBPOS01".toUTF8 ++ k 5 ++ k 8 ++ le 40 8 ++ le 0 17,false,true⟩
private def oldCfg (n id : Nat) : Account :=
  let bump := if n == 232 then 224 else 232
  { cfg with key := k id, data := cfg.data.extract 0 bump ++ le 42 1 ++ le 0 (n-bump-1) }
private def oldBallot (n : Nat) : Account :=
  { ballot with data := ballot.data.extract 0 72 ++ ⟨Array.replicate (n-72) 99⟩ }
private def retract (c b : Account) (pos : Account := position) (sign : Bool := true)
    (action : ByteArray := le 2 1) (r : Runtime := rt) :=
  retractLegacyVote r [{ owner with signer := sign },c,b,prop 0,pos,pool,owner,
    {key := k 4, owner := k 0}] action

private def legacyCheck (n id len stop : Nat) (seeds : List ByteArray) : Bool := Id.run do
  let c := oldCfg n id
  let b := oldBallot len
  let some plan := retract c b | return false
  let next := plan.ballotAfterSuccess
  return plan.signerSeeds == seeds ++ [le 42 1] && plan.program == k 4 &&
    plan.accounts == [(k id,true,false),(k 5,false,false),(k 10,false,true),(k 8,true,false)] &&
    plan.data.data == #[6,0] && next.size == len &&
    next.extract 0 40 == b.data.extract 0 40 && next.extract 40 stop == le 0 (stop-40) &&
    next.extract stop len == b.data.extract stop len && (retract c { b with data := next }).isNone

#guard legacyCheck 232 11 112 88 byCoin
#guard legacyCheck 232 12 112 88 byPool
#guard legacyCheck 240 12 120 96 byPool
#guard legacyCheck 248 12 120 96 byPool
#guard (retract (oldCfg 240 11) (oldBallot 120)).isNone
#guard (retract (oldCfg 232 11) (oldBallot 120)).isNone
#guard (retract (oldCfg 248 12) (oldBallot 112)).isNone
#guard (retract cfg ballot).isNone
#guard (retract (oldCfg 232 11) (oldBallot 112) position false).isNone
#guard (retract (oldCfg 240 12) (oldBallot 120) position true (le 2 9)).isNone
#guard (retract (oldCfg 240 12) (oldBallot 120) {position with key := k 99}).isNone
private def ambiguous : Runtime := {rt with derive := fun p s =>
  if s == byCoin then (k 12,42) else rt.derive p s}
#guard (retract (oldCfg 232 12) (oldBallot 112) position true (le 2 1) ambiguous).isNone

end DecisionGov.LegacyVoteTests
