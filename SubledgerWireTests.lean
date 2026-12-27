import DecisionGov.SubledgerWire

/-! Rust subledger layout vectors and pure instruction checks. PDA answers
    below are independent solders 0.29 Pubkey.find_program_address vectors.
    A fixture responds only to the listed program and exact unbumped seeds. -/
set_option autoImplicit false
namespace DecisionGov.SubledgerWireTests
open SubledgerWire MetaWire

private def program := 0xdc2e1eedaa10b7d1f35a42eb10391c23d5b9d35445936104d8faa206
private def k (n : Nat) := le n 32
private def u (n : Nat) := le n 8
private def b (n : Nat) := le n 1
private def poolPrefix := "subledger_pool".toUTF8
private def historical := [poolPrefix,k 1,u 17,k 2,k 3,k 4,b 1,b 1,u 600,u 100,u 1000]
private def historicalAddress : Nat → Option (Nat × Nat)
  | 3 => some (0x38e017513d876488d298a61e2c1017687a3853e4584a41af2c36b2edc4d0f9fc,255)
  | 5 => some (0xd593048f0080c683111626f200e4164a710b9cc78243feed3ca7710bdaf1aabe,255)
  | 6 => some (0x9c8963763f1939acb1f28ee54735251b458d3e45ab2590da02984fd9093da745,255)
  | 8 => some (0xc2a4d8e12f0d73ec96560226c721841c565bb9c4e1f4f6ca56a68cf9491b2817,255)
  | 9 => some (0x2b314b05034a5b7ae53244f174c513a8e9f87b802528c78be0c6d3c13c10022c,253)
  | 10 => some (0xcbc04571236a2bd07b73c18b79c340f6d39f4a09addd3928e9483a49b6288ced,253)
  | 11 => some (0x19f9fb18ad926a7966feacea80ac60b026be30b6aeb5c8244360d58da2b8022c,255)
  | _ => none

private def own := 0xb658243988ddfe1df75d351f77944a8caf4ed6ca51fd58b79d4fae57be7d5d3
private def ins := 0x16252d5c3f1bd84f758eba46b3c537b09f27cd4015497eccdb915d02cf34aa36
private def vote := 0x5091aef2e46f54871951aa4d4cf77ffd3604da40b210d81b0bcffae580acb23b
private def authority := 0x172ee0a9e71658a70498e3e8e018c2c33f424caf9cac6388336311067e78bcb4
private def ata := 0xcfb1fff3599b6fdb4d7ce2e29059ef2cf78529e4f13ca8eb89b6402060c69a3c
private def defaultIns := 0x77b584875b09bdffecec35b4c07dbe35f07f347ee8d32e940100c41c1511dbd
private def defaultVote := 0x6ce01f494f03339f340bb21889bbc44d47cea10f20083866ae708659ade7306d

private def oracle : FindPda := fun id s => do
  if id == program then
    if s == historical.take s.length then historicalAddress s.length
    else if s == [poolPrefix,k 1,u 17,k 0,k 0,k 0,b 1,b 1,u (2^64-1),u 0,u 0] then some (own,255)
    else if s == [poolPrefix,k 1,u 0,k 2,k 3,k 4,b 0,b 0,u 600,u 100,u 1000] then some (ins,254)
    else if s == [poolPrefix,k 1,u 0,k 2,k 3,k 4,b 0,b 0,u 1512000,u 0,u 38880000] then
      some (defaultIns,254)
    else none
  else if id == genesisVote && s == ["gv_config".toUTF8,k 4,k ins,u 1000,u 100] then some (vote,255)
  else if id == genesisVote && s == ["gv_config".toUTF8,k 4,k defaultIns,u 38880000,u 0] then
    some (defaultVote,254)
  else if id == 3 && s == ["vault".toUTF8,k 2] then some (authority,254)
  else if id == associatedToken && s == [k authority,k splToken,k 1] then some (ata,253)
  else none

private def sample : Pool := {
  mint := 1, assetId := 17, vault := 5, outstandingPrincipal := 91, policy := 1, domain := 1
  bump := 255, shareGeneration := 17, marketSlab := 2, percolatorProgram := 3
  voteAuthority := 6, totalShares := 123456, coinMint := 4, depositDeadlineSlot := 700
  depositWindowSlots := 600, depositStartSlot := 100, bootstrapDelaySlots := 1000 }

private def account (len n : Nat) (p := sample) : Option Account := do
  let (key,bump) ← historicalAddress n
  let d ← Pool.serialize {p with bump} (le 0 len)
  return ⟨key,program,d⟩

private def layout (len n : Nat) (v : PoolSeedVersion) : Bool := Id.run do
  let some a := account len n | return false
  let some p := Pool.deserialize a.data | return false
  return validatePoolPda oracle program a p == some v &&
    invokeSignedForPool oracle program a == some (historical.take n ++ [b p.bump]) &&
    p.shareGeneration == (if len ≥ 208 then 17 else 0) &&
    p.totalShares == (if len ≥ 208 then 123456 else 0) &&
    p.voteAuthority == (if len ≥ 192 then 6 else 0) &&
    p.depositDeadlineSlot == (if len == 216 || decide (len ≥ 256) then 700 else 2^64-1) &&
    p.coinMint == (if len ≥ 240 then 4 else 0) &&
    p.depositWindowSlots == (if len ≥ 256 then 600 else 2^64-1) &&
    p.depositStartSlot == (if len ≥ 264 then 100 else 0) &&
    p.bootstrapDelaySlots == (if len ≥ 272 then 1000 else 0) &&
    p.serialize (le 0 len) == some a.data &&
    (validatePoolPda oracle program a {p with bump := 1}).isNone &&
    (validatePoolPda oracle program {a with key := 0} p).isNone

#guard layout 96 3 .base && layout 160 3 .base
#guard layout 192 3 .base && layout 192 5 .market
#guard layout 208 5 .market && layout 216 5 .market
#guard layout 240 6 .coin && layout 240 8 .policyDomain
#guard layout 256 9 .window && layout 264 10 .start
#guard layout 272 11 .bootstrap && layout 281 11 .bootstrap
#guard (account 208 3 >>= invokeSignedForPool oracle program).isNone
#guard (account 272 10 >>= invokeSignedForPool oracle program).isNone
#guard [0,95,97,159,161,191,193,207,209,215,217,239,241,255,257,263,265,271].all (!supportedPoolSize ·)
#guard [0,95,97,103,105,119].all (!supportedPositionSize ·)
#guard positionSeeds own 7 == ["subledger_position".toUTF8,k own,k 7]

private def rawPool := "SUBPOOL1".toUTF8 ++ k 1 ++ u 17 ++ k 5 ++ u 91 ++ b 1 ++ b 255 ++ b 1 ++
  le 17 5 ++ k 2 ++ k 3 ++ k 6 ++ le 123456 16 ++ k 4 ++ u 700 ++ u 600 ++ u 100 ++ u 1000
private def change (d : ByteArray) (atByte n : Nat) := d.extract 0 atByte ++ b n ++ d.extract (atByte+1) d.size
#guard Pool.deserialize rawPool == some sample
#guard sample.serialize (le 0 272 ++ b 73) == some (rawPool ++ b 73)
#guard [0,88,90].all fun i => (Pool.deserialize (change rawPool i 2)).isNone
#guard (Pool.serialize {sample with shareGeneration := 2^40} rawPool).isNone
#guard (Pool.serialize {sample with totalShares := 2^128} rawPool).isNone

private def pos : Position := {
  pool := ins, owner := 7, principal := 91, withdrawnAmount := 3
  startSlot := 400, shareGeneration := 2^40-1, shares := 2^128-1}
private def base := "SUBPOS01".toUTF8 ++ k ins ++ k 7 ++ u 91 ++ u 3 ++ b 0
private def tenured := base ++ u 400 ++ b 0
private def rawPos := tenured ++ b 0 ++ le (2^40-1) 5 ++ le (2^128-1) 16
#guard Position.deserialize rawPos == some pos
#guard pos.serialize (le 0 120 ++ b 19) == some (rawPos ++ b 19)
#guard pos.serialize (le 0 96) == some (base ++ le 0 7)
#guard pos.serialize (le 0 104) == some (tenured ++ le 0 6)
#guard [0,88,97,98].all fun i => (Position.deserialize (change rawPos i 2)).isNone
#guard (Position.deserialize (change rawPos 98 1)).isNone
#guard (Position.serialize {pos with terminalReturnSlot := some 0} rawPos).isNone
private def retired (slot : Option Nat) : Position := { pos with
  withdrawn := true, principal := 0
  terminalReturned := true, shareGeneration := 0, terminalReturnSlot := slot }
private def roundTrip (t : Option Nat) := (retired t).serialize rawPos >>= Position.deserialize
#guard roundTrip none == some (retired none)
#guard roundTrip (some 0) == some (retired (some 0))
#guard roundTrip (some (2^40-2)) == some (retired (some (2^40-2)))
#guard (roundTrip (some (2^40-1))).isNone
#guard requireFullExitSnapshot (u 91 ++ u 400) pos
#guard !requireFullExitSnapshot (u 90 ++ u 400) pos
#guard !requireFullExitSnapshot (u 91 ++ u 399) pos
#guard !requireFullExitSnapshot (u 91 ++ u 400 ++ b 0) pos

private def token (key owner : Nat) : Account :=
  ⟨key,splToken,k 1 ++ k owner ++ u 25 ++ le 0 36 ++ b 1 ++ le 0 56⟩
private def ownArgs : InitAccounts := ⟨true,1,⟨own,0,.empty⟩,token 5 own,0⟩
private def ownIx := b 0 ++ u 17 ++ b 1 ++ b 1
private def initOwn := processInitPool oracle program
private def changedVault (a : InitAccounts) (i n : Nat) : InitAccounts :=
  {a with vault := {a.vault with data := change a.vault.data i n}}
#guard tokenBalance ownArgs.vault == some 25
#guard (initOwn ownArgs ownIx).any fun a =>
  a.key == own && a.owner == program && a.data.size == 272 &&
  (Pool.deserialize a.data).any fun p =>
    !p.isInsurance && p.domain == 1 && p.bump == 255 && p.depositDeadlineSlot == 2^64-1
#guard (initOwn {ownArgs with payerSigns := false} ownIx).isNone
#guard (initOwn {ownArgs with system := 12} ownIx).isNone
#guard (initOwn {ownArgs with vault := {ownArgs.vault with owner := 5}} ownIx).isNone
#guard (initOwn ownArgs (ownIx ++ b 0)).isNone
#guard [32,72,109,121,129].all fun off => (initOwn (changedVault ownArgs off 1) ownIx).isNone
#guard (initOwn (changedVault ownArgs 0 9) ownIx).isNone
#guard (initOwn (changedVault ownArgs 108 2) ownIx).isNone
#guard (tokenBalance (changedVault ownArgs 108 2).vault) == some 25
#guard (tokenBalance (changedVault ownArgs 109 2).vault).isNone

private def insArgs : InitAccounts := ⟨true,1,⟨ins,0,.empty⟩,token ata authority,0⟩
private def insIx := b 3 ++ u 0 ++ b 0 ++ u 600 ++ u 100 ++ u 1000
private def initIns (now : Nat) (a := insArgs) (v := vote) (ix := insIx) :=
  processInitInsurancePool oracle program now a 2 3 v 4 ix
private def opened (now : Nat) := (initIns 1).any (insuranceDepositOpen oracle program now)
private def defaultSchedule (now : Nat) :=
  initIns now {insArgs with pool := ⟨defaultIns,0,.empty⟩} defaultVote (b 3 ++ u 0 ++ b 0)
#guard (defaultSchedule 1511999).any (insuranceDepositOpen oracle program 0)
#guard (defaultSchedule 1512000).isNone
#guard (initIns 699).isSome && (initIns 700).isNone
#guard !opened 99 && opened 100 && opened 699 && !opened 700
#guard (initIns 10 insArgs 0).isNone
#guard (initIns 10 insArgs vote (change insIx 1 1)).isNone
#guard (initIns 10 insArgs vote (insIx ++ b 0)).isNone
#guard (initIns 10 {insArgs with vault := token 123 authority}).isNone
#guard (initIns 10 (changedVault insArgs 108 2)).isSome
#guard (initIns 10 (changedVault insArgs 108 0)).isNone
#guard !(account 264 10).any (insuranceDepositOpen oracle program 150)
#guard (initIns 0).any fun a =>
  processAcceptOperator oracle program true a 2 3 (b 7) ==
    some [le 65 3 ++ b 1 ++ k ins,le 65 3 ++ b 2 ++ k ins,le 65 3 ++ b 0 ++ k ins] &&
  (processAcceptOperator oracle program false a 2 3 (b 7)).isNone &&
  (processAcceptOperator oracle program true a 8 3 (b 7)).isNone

private def toggle (size : Nat) (signer := some vote) (owner := some 7)
    (ix := b 6 ++ b 1) : Option Account := do
  let a ← initIns 0
  let d ← pos.serialize (le 0 size)
  processSetVoteLock program signer owner a ⟨9,program,d⟩ ix
private def locked (n : Nat) := (toggle n).bind fun x => (Position.deserialize x.data).map (·.voteLocked)
#guard locked 96 == some false && locked 104 == some true && locked 120 == some true
#guard (toggle 120 none).isNone && (toggle 120 (some 1)).isNone
#guard (toggle 120 (some vote) none).isNone && (toggle 120 (some vote) (some 3)).isNone
#guard [b 6, b 6 ++ b 2, b 6 ++ b 1 ++ b 0, b 5 ++ b 1].all fun ix =>
  (toggle 120 (some vote) (some 7) ix).isNone
#guard (initIns 0).any fun a => (toggle 120).any fun x =>
  (processSetVoteLock program (some vote) (some 7) a x (b 6 ++ b 0)).any fun y => y.data == rawPos
#guard (initIns 0).any fun a => (toggle 120).any fun x =>
  let lock := fun pool pos => processSetVoteLock program (some vote) (some 7) pool pos (b 6 ++ b 1)
  (lock {a with owner := 0} x).isNone && (lock a {x with owner := 0}).isNone &&
  (lock {a with key := 0} x).isNone && (lock {a with data := change a.data 160 0} x).isNone

private def positive (a : Account) := processAssertPrincipal oracle program [a] (b 11)
private def clear (a : Account) := processAssertNoPrincipal oracle program [a] (b 10)
private def principal : Pool := {sample with policy := 0}
#guard (initIns 1).any clear
#guard (account 192 5 principal).any positive
#guard (account 208 5 principal).any positive
#guard !(account 208 5 {principal with totalShares := 0}).any positive
#guard !(account 208 5 {principal with outstandingPrincipal := 0}).any clear
#guard (account 208 5 {sample with outstandingPrincipal := 0}).any clear
#guard !(account 208 5 sample).any positive
#guard (account 208 5 principal).any fun a =>
  !positive {a with owner := 0} && !positive {a with key := 0} &&
  !processAssertPrincipal oracle program [a,a] (b 11) &&
  !processAssertPrincipal oracle program [a] (b 11 ++ b 0)

end DecisionGov.SubledgerWireTests
