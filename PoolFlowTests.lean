import DecisionGov.PoolFlow

/-! d1a147c own-vault instruction vectors. Addresses and bumps were generated
    independently with solders 0.29 Pubkey.find_program_address. Token balances
    are explicit live inputs for each instruction, including intervening yield. -/
set_option autoImplicit false
namespace DecisionGov.PoolFlowTests
open PoolFlow SubledgerWire MetaWire

private def k (n : Nat) := le n 32
private def u (n : Nat) := le n 8
private def b (n : Nat) := le n 1
private def program := 0xdc2e1eedaa10b7d1f35a42eb10391c23d5b9d35445936104d8faa206
private def old := 0x38e017513d876488d298a61e2c1017687a3853e4584a41af2c36b2edc4d0f9fc
private def principal := 0x26dcdbc5a9c357d3dd32148ecc8b99bd5f5d00112095619dca1ad0626f783d60
private def principalPos := 0xdaf03a8290e2c97d6babf55a5e8c235788a54923005fbf1bb2375b58edcee7fa
private def surplus := 0xb658243988ddfe1df75d351f77944a8caf4ed6ca51fd58b79d4fae57be7d5d3
private def early := 0xdfaebf7e95a87dd32bdf87e973348aeb037ba626f221946e415c8bbc4c42cccb
private def late := 0x9a7bcfd1ffcaf19f793931c6b5cd4d7d59ad1cc33ae5d1f785b39a80a761875b
private def ins := 0x16252d5c3f1bd84f758eba46b3c537b09f27cd4015497eccdb915d02cf34aa36
private def vote := 0x5091aef2e46f54871951aa4d4cf77ffd3604da40b210d81b0bcffae580acb23b
private def auth := 0x172ee0a9e71658a70498e3e8e018c2c33f424caf9cac6388336311067e78bcb4
private def ata := 0xcfb1fff3599b6fdb4d7ce2e29059ef2cf78529e4f13ca8eb89b6402060c69a3c
private def base := ["subledger_pool".toUTF8,k 1,u 17]
private def ownSeeds (policy : Nat) := base ++ [k 0,k 0,k 0,b policy,b 1,u (2^64-1),u 0,u 0]
private def posSeeds (pool owner : Nat) := ["subledger_position".toUTF8,k pool,k owner]
private def insSeeds := ["subledger_pool".toUTF8,k 1,u 0,k 2,k 3,k 4,b 0,b 0,u 600,u 100,u 1000]
private def find : FindPda := fun id s =>
  if id == program then
    if s == base then some (old,255)
    else if s == ownSeeds 0 then some (principal,254)
    else if s == ownSeeds 1 then some (surplus,255)
    else if s == posSeeds principal 7 then some (principalPos,254)
    else if s == posSeeds surplus 7 then some (early,251)
    else if s == posSeeds surplus 8 then some (late,253)
    else if s == insSeeds then some (ins,254)
    else none
  else if id == genesisVote && s == ["gv_config".toUTF8,k 4,k ins,u 1000,u 100] then some (vote,255)
  else if id == 3 && s == ["vault".toUTF8,k 2] then some (auth,254)
  else if id == associatedToken && s == [k auth,k splToken,k 1] then some (ata,253)
  else none

private def env (slot : UInt64) : Env := ⟨program,find,slot,fun n => (2*n).toUInt64⟩
private def key (n : Nat) : Info := {key := n, owner := 0, data := .empty}
private def signer (n : Nat) : Info := {key n with signer := true,writable := true}
private def empty (n : Nat) (funded : UInt64 := 0) : Info :=
  {key n with writable := true,lamports := funded}
private def info (a : Account) : Info := {toAccount := a,writable := true}
private def token (n who amount : Nat) : Info := {
  key := n, owner := splToken, writable := true
  data := k 1 ++ k who ++ u amount ++ le 0 36 ++ b 1 ++ le 0 56 }
private def init (address policy : Nat) := processInstruction (env 0)
  [signer 7,key 1,empty address,token 5 address 0,key 0] (b 0 ++ u 17 ++ b policy ++ b 1)
private def pool (plan : Option Plan) : Option Info := do return info (← (← plan).writes[0]?)
private def pos (plan : Option Plan) : Option Info := do return info (← (← plan).writes[1]?)
private def p (plan : Option Plan) := (pool plan).bind fun a => Pool.deserialize a.data
private def q (plan : Option Plan) := (pos plan).bind fun a => Position.deserialize a.data
private def calls (plan : Option Plan) := plan.map (·.calls)
private def dep (amount : Nat) := b 1 ++ u amount
private def exitIx (amount slot : Nat) := b 2 ++ u amount ++ u slot
private def args (owner : Nat) (a x : Info) (balance : Nat) :=
  [signer owner,a,x,token (owner+100) owner 500,token 5 a.key balance,key splToken]
private def deposit (owner : Nat) (a x : Option Info) (balance amount : Nat) (slot : UInt64) :
    Option Plan := do
  processInstruction (env slot) (args owner (← a) (← x) balance ++ [key 0]) (dep amount)
private def withdraw (owner : Nat) (a x : Option Info) (balance amount slot : Nat) :
    Option Plan := do
  processInstruction (env 700) (args owner (← a) (← x) balance) (exitIx amount slot)

private def start := init principal 0
private def first := deposit 7 (pool start) (some (empty principalPos 13)) 0 50 100
private def top := deposit 7 (pool first) (pos first) 50 30 130
private def healthy := withdraw 7 (pool top) (pos top) 120 80 130
private def wiped := withdraw 7 (pool top) (pos top) 0 80 130

#guard (p start).any fun x => x.bump == 254 && !x.isInsurance && x.totalShares == 0
#guard (calls start).any fun cs => cs.length == 3 &&
  cs[1]?.map (·.seeds) == some (ownSeeds 0 ++ [b 254])
#guard calls first == some [
    ⟨0,[⟨7,true,true⟩,⟨principalPos,false,true⟩],le 2 4 ++ u 227,[]⟩,
    ⟨0,[⟨principalPos,true,true⟩],le 8 4 ++ u 120,posSeeds principal 7 ++ [b 254]⟩,
    ⟨0,[⟨principalPos,true,true⟩],le 1 4 ++ k program,posSeeds principal 7 ++ [b 254]⟩,
    ⟨splToken,[⟨107,false,true⟩,⟨5,false,true⟩,⟨7,true,false⟩],b 3 ++ u 50,[]⟩]
#guard (p first).any fun x => x.outstandingPrincipal == 50 && x.totalShares == 0
#guard (q first).any fun x => x.owner == 7 && x.principal == 50 && x.startSlot == 100
#guard (calls top).any fun xs => xs.length == 1
#guard (q top).any fun x => x.principal == 80 && x.startSlot == 130 && x.shares == 0
#guard (withdraw 7 (pool top) (pos top) 120 50 100).isNone
#guard (withdraw 7 (pool top) (pos top) 120 80 100).isNone
#guard (withdraw 7 (pool top) (pos top) 120 50 130).isNone
#guard (withdraw 8 (pool top) (pos top) 120 80 130).isNone
#guard (q healthy).any fun x =>
  x.withdrawn && x.withdrawnAmount == 80 && x.principal == 80 && x.startSlot == 130
#guard calls healthy == some [
    ⟨splToken,[⟨5,false,true⟩,⟨107,false,true⟩,⟨principal,true,false⟩],
     b 3 ++ u 80,ownSeeds 0 ++ [b 254]⟩]
#guard (q (withdraw 7 (pool top) (pos top) 29 80 130)).any fun x => x.withdrawnAmount == 29
#guard (p wiped).any fun x => x.outstandingPrincipal == 0
#guard (q wiped).any fun x => x.withdrawn && x.withdrawnAmount == 0
#guard calls wiped == some []
#guard (withdraw 7 (pool wiped) (pos wiped) 12 80 130).isNone
#guard (deposit 7 (pool healthy) (pos healthy) 40 5 200).isNone
#guard (deposit 7 (pool start) (some (empty early)) 0 5 200).isNone
#guard (deposit 7 (pool start) (some (empty principalPos)) 0 0 200).isNone
#guard (deposit 7 (pool first) (pos first) 50 (2^64-1) 200).isNone

-- The first 100 earns yield before the late 100 arrives. Floor pricing and
-- the virtual offset leave two units reserved after the last redemption.
private def openSurplus := init surplus 1
private def one := deposit 7 (pool openSurplus) (some (empty early 300)) 0 100 40
private def two := deposit 8 (pool one) (some (empty late)) 200 100 80
private def left := withdraw 8 (pool two) (pos two) 300 100 80
private def done := withdraw 7 (pool left) (pos one) 201 100 40
#guard (calls one).any fun xs => xs.length == 3
#guard (p one).any fun x => x.totalShares == 100000000
#guard (q two).any fun x => x.shares == 50248756
#guard (p two).any fun x => x.totalShares == 150248756 && x.outstandingPrincipal == 200
#guard (q left).any fun x => x.withdrawnAmount == 99 && x.shares == 0
#guard (p left).any fun x => x.totalShares == 100502488 && x.outstandingPrincipal == 100
#guard (q done).any fun x => x.withdrawnAmount == 199
#guard (p done).any fun x => x.totalShares == 2000000 && x.outstandingPrincipal == 0
#guard (deposit 7 (pool openSurplus) (some (empty early)) 2000000 1 40).isNone
#guard (deposit 7 (pool openSurplus) (some (empty early)) 1 (2^64-1) 40).isNone

-- Legacy sizes support exits with raw pro-rata pricing. Position address
-- derivation is a deposit check. Withdrawal authenticates the pool schema.
private def legacyPool (policy : Nat) : Option Info := do
  let x : Pool := {mint := 1, assetId := 17, vault := 5, policy, domain := 1,
                   bump := 255, outstandingPrincipal := 90}
  return info ⟨old,program,← x.serialize (le 0 96)⟩
private def older (poolKey : Nat) : Option Info := do
  let x : Position := {pool := poolKey,owner := 7,principal := 30}
  return info ⟨principalPos,program,← x.serialize (le 0 96)⟩
private def legacyExit (policy balance : Nat) := withdraw 7 (legacyPool policy) (older old) balance 30 0
#guard (q (legacyExit 0 125)).any fun x => x.withdrawnAmount == 30
#guard (q (legacyExit 1 125)).any fun x => x.withdrawnAmount == 41
#guard (q (legacyExit 0 40)).any fun x => x.withdrawnAmount == 13
#guard (calls (legacyExit 1 125)).any fun cs => cs[0]?.map (·.seeds) == some (base ++ [b 255])
#guard (deposit 7 (legacyPool 0) (older old) 90 12 100).isNone
#guard (withdraw 7 (pool top) (older principal) 80 30 0).isNone
#guard (deposit 7 (pool top) (older principal) 80 30 110).isNone

private def checkAccounts : Bool := Id.run do
  let some a := pool top | return false
  let some x := pos top | return false
  let ok := args 7 a x 80
  let run := processInstruction (env 130)
  let exit := exitIx 80 130
  return (run (ok ++ [key 23]) exit).isSome &&
    (run (ok.set 0 (key 7)) exit).isNone &&
    (run (ok.set 1 {a with owner := 0}) exit).isNone &&
    (run (ok.set 2 {x with writable := false}) exit).isNone &&
    (run (ok.set 3 (token 107 8 0)) exit).isNone &&
    (run (ok.set 4 (token 6 principal 80)) exit).isNone &&
    (run (ok.set 5 (key 11)) exit).isNone &&
    (run ok (exit ++ b 0)).isNone && (run ok (dep 10)).isNone &&
    (run (ok ++ [key 0]) (dep 10 ++ b 0)).isNone &&
    (run (ok ++ [key 3]) (dep 10)).isSome
#guard checkAccounts

-- Rust derives different addresses on entry and exit. Omit precisely one
-- canonical answer at a time while keeping the same account bytes.
private def onlyPool := {env 140 with
  find := fun id s => if s == ownSeeds 0 then find id s else none}
private def onlyPosition := {env 140 with
  find := fun id s => if s == posSeeds principal 7 then find id s else none}
#guard (pool top).any fun a => (pos top).any fun x =>
  let accounts := args 7 a x 80 ++ [key 0]
  (processInstruction onlyPosition accounts (dep 5)).isSome &&
  (processInstruction onlyPool accounts (dep 5)).isNone &&
  (processInstruction onlyPosition accounts (exitIx 80 130)).isNone &&
  (processInstruction onlyPool accounts (exitIx 80 130)).isSome
private def extended : Option Plan := do
  let a ← pool top
  let x ← pos top
  deposit 7 (some {a with data := a.data ++ b 42}) (some {x with data := x.data ++ b 99}) 80 5 140
#guard (pool extended).any fun a => a.data.size == 273 && word a.data 272 1 == some 42
#guard (pos extended).any fun x => x.data.size == 121 && word x.data 120 1 == some 99
#guard (pool start).any fun a =>
  let input := args 7 a (empty principalPos) 0
  (processInstruction (env 0) (input ++ [key 3]) (dep 8)).isNone &&
  (processInstruction (env 0) (input ++ [key 0]) (dep 8)).isSome

-- Exercise the delegated insurance initialization, dual-signature lock,
-- receive-operator payloads and exact-count principal assertions.
private def insured := processInstruction (env 0)
  [signer 7,key 1,empty ins,token ata auth 0,key 2,key 3,key 0,key vote,key 4]
  (b 3 ++ u 0 ++ b 0 ++ u 600 ++ u 100 ++ u 1000)
private def lock : Option Plan := do
  let x : Position := {pool := ins,owner := 7,principal := 30}
  let d ← x.serialize (le 0 120)
  processInstruction (env 0) [signer vote,← pool insured,info ⟨9,program,d⟩,signer 7] (b 6 ++ b 1)
private def operator : Option Plan := do
  processInstruction (env 0) [signer 7,← pool insured,empty 2,key 3] (b 7)
#guard (p insured).any Pool.isInsurance
#guard (pool lock).any fun x => (Position.deserialize x.data).any Position.voteLocked
#guard (calls operator).any fun cs => cs.length == 3 &&
  cs.map (·.data) == [1,2,0].map (fun n => le 65 3 ++ b n ++ k ins) &&
  cs.all (fun c => c.program == 3 && c.seeds == insSeeds ++ [b 254])
#guard (pool insured).any fun a =>
  (processInstruction (env 0) [a] (b 10)).isSome &&
  (processInstruction (env 0) [a,a] (b 10)).isNone &&
  (processInstruction (env 0) [a] (b 11)).isNone &&
  (processInstruction (env 0) [a] .empty).isNone
private def fundedInsurance : Option Info := do
  let a ← pool insured
  let x ← Pool.deserialize a.data
  let d ← Pool.serialize {x with outstandingPrincipal := 30,totalShares := 900} a.data
  return {a with data := d}
#guard fundedInsurance.any fun a =>
  (processInstruction (env 0) [a] (b 11)).isSome &&
  (processInstruction (env 0) [a] (b 10)).isNone
#guard fundedInsurance.any fun a => (pool lock).any fun x =>
  let input := [signer 7,a,x,token 107 7 0,token ata auth 30,key splToken,key 0]
  (processInstruction (env 0) input (exitIx 30 0)).isNone &&
  (processInstruction (env 0) input (dep 10)).isNone
#guard [4,5,8,9,12,13,255].all fun n => (processInstruction (env 0) [] (b n)).isNone

end DecisionGov.PoolFlowTests
