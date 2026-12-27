import DecisionGov.BookExecution

/-! Integer vectors from twap-program/tests/chain.rs at d1a147c. The
synthetic engine layout below is test-only. No VM or live transaction. -/
set_option autoImplicit false
namespace DecisionGov.BookExecutionTests
open TwapWire BookExecution
open MetaWire (le word)
open LegacyVote (Account)
open Auction (Pair)

private def fills (bids : List Pair) (budget : Nat) (reserveNum : Nat := 0)
    (reserveDen : Nat := 1) : Option (List Pair) := do
  let r ← clear bids reserveNum reserveDen budget
  return r.fills.toList.take bids.length

private def result (bids : List Pair) (budget : Nat) (reserveNum : Nat := 0)
    (reserveDen : Nat := 1) := (clear bids reserveNum reserveDen budget).map (·.outcome)

-- Stable priority, reserve and physical slot identity.
#guard (eligible [(1,3),(2,1),(1,1),(6,3),(0,1),(2,0)] 1 1).map (·.map Bid.slot) ==
  some [1,3,2]
#guard fills [(0,0),(4,2),(2,1)] 2 == some [(0,0),(4,2),(0,0)]
#guard fills [(2,1),(1,1)] 4 max128 max128 == some [(1,1),(1,1)]
#guard fills [(1,1),(4,1),(2,1)] 2 == some [(0,0),(3,1),(2,1)]
#guard result [] 100 == some .roll && result [(2,1)] 0 == some .roll
#guard result [(10,11)] 50 1 1 == some .roll
#guard result [(801,400001)] 400000 1 500 == some .refund
#guard result (List.replicate 32 (801,400001)) 400000 1 500 == some .refund
#guard (clear (List.replicate 33 (1,1)) 0 1 50).isNone
#guard (clear [(2^64,1)] 0 1 50).isNone && (clear [(1,1)] 0 1 (2^64)).isNone
#guard fills [(max64,max64)] max64 max128 max128 == some [(max64,max64)]

-- e2e_buy_burn_uniform_price_dutch_auction and partial_marginal_fill.
#guard fills [(600000,200000),(400000,200000),(100000,200000)] 400000 ==
  some [(400001,200000),(400000,200000),(0,0)]
#guard fills [(900000,300000),(400000,200000)] 400000 ==
  some [(600001,300000),(200000,100000)]

-- Preflight, aggregate dust and admission at an equal marginal rate.
#guard fills [(2,1),(399998,400000)] 400000 == some [(0,0),(399998,400000)]
#guard fills (List.replicate 3 (2,199) ++ [(4000,400000)]) 400000 ==
  some (List.replicate 3 (1,100) ++ [(3997,399700)])
#guard fills (List.replicate 30 (2,3669) ++ [(158,289930),(29,53215)]) 400000 ==
  some (List.replicate 30 (1,1835) ++ [(158,289930),(29,53215)])

-- Provisional exclusion, skipped priority, equal-USD improvements.
#guard fills [(31,1),(21,14)] 3 == some [(2,1),(3,2)]
#guard fills [(3,1),(2,1)] 2 == some [(3,1),(2,1)]
#guard fills [(10,3),(4,2)] 2 == some [(3,1),(2,1)]
#guard fills [(16,5),(5,2)] 4 == some [(6,2),(5,2)]
#guard fills [(801,400001),(800,400000)] 400000 1 500 == some [(0,0),(800,400000)]
#guard fills [(299999,199999),(299999,199999),(600000,400000)] 400000 ==
  some [(299999,199999),(299999,199999),(3,2)]

-- Exact marginal lot, bounded interior fractions, and off-ray interior lot.
#guard fills (List.replicate 3 (2,2) ++ [(5,7),(2,3)]) 10 ==
  some (List.replicate 3 (1,1) ++ [(2,3),(2,3)])
#guard fills (List.replicate 10 (11,23) ++ [(227,480),(11,24)]) 254 ==
  some (List.replicate 10 (10,21) ++ [(8,17),(11,24)])
#guard fills (List.replicate 10 (3,3) ++ [(11,14),(3,4)]) 34 ==
  some (List.replicate 10 (2,2) ++ [(7,9),(3,4)])

-- e2e_uniform_repricing_cascade_is_compute_bounded_and_conserves_escrow.
-- These tests check the allocation and conservation only, never CU.
private def cascade : List Pair := [
  (3,13),(21,4),(16,9),(7,13),(9,6),(10,4),(2,10),(17,4),
  (8,10),(19,4),(10,6),(9,10),(7,8),(16,6),(5,3),(15,1),
  (20,11),(3,5),(18,3),(4,12),(10,12),(5,13),(11,12),(8,11),
  (21,12),(15,4),(16,11),(9,14),(13,3),(11,3),(3,4),(12,7)]
#guard (clear cascade 0 1 7).map (fun r => (r.coin,r.usd)) == some (23,7)

private def safe (bids : List Pair) (budget : Nat) : Bool :=
  match clear bids 0 1 budget with
  | none => false
  | some r =>
    r.usd <= budget && totals r.fills == (r.coin,r.usd) &&
    (bids.zip r.fills.toList).all fun ((coin,quote),(sold,paid)) =>
      sold <= coin && paid <= quote && sold * quote <= paid * coin &&
      ((sold == 0) == (paid == 0)) &&
      (r.marginal.all fun b => sold * b.usd >= paid * b.coin)
#guard safe cascade 7

-- 4^4 two-bid combinations and nine budgets, including empty budgets.
#guard (List.range 16).all fun a => (List.range 16).all fun b =>
  (List.range 9).all fun budget =>
    safe [(a/4+1,a%4+1),(b/4+1,b%4+1)] budget

private def z (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def k (n : Nat) := le n 32
private def tag (n : Nat) := le n 1
private def pair (coin usd : Nat) := le coin 16 ++ le usd 16
private def edit (d : ByteArray) (i : Nat) (v : ByteArray) :=
  d.extract 0 i ++ v ++ d.extract (i+v.size) d.size

private def head := "TWAPBOK1".toUTF8 ++ k 6 ++ k 1 ++ k 13 ++ k 16 ++ k 17 ++ k 19 ++
  pair 0 1 ++ le 15 8 ++ le 115 8 ++ tag 0 ++ tag 1 ++ tag 252 ++ tag 253 ++
  k 18 ++ le 5 8 ++ le 120 8

private def slot (i : Nat) (legs : Pair) :=
  tag 1 ++ tag 0 ++ k (100+i) ++ k (200+i) ++ k (300+i) ++ pair legs.1 legs.2 ++
    z 32 ++ le 100 8 ++ le 115 8

private def book (bids : List Pair) :=
  (bids.zipIdx.foldl (fun d (p,i) => d ++ slot i p) head) ++ z ((32-bids.length)*178)

private def bytes (d : ByteArray) (budget : Nat) (now : UInt64 := 115) :=
  (settleBook d now budget).map Prod.snd

private def bids := [(600000,200000),(400000,200000),(100000,200000)]
private def three := book bids

#guard (bytes three 400000 114).isNone
#guard (bytes three 400000 0xfffffffffffffff1).isNone
#guard (bytes (edit three 248 (tag 1)) 400000 130).isNone
#guard (bytes (three.extract 0 5988) 400000).isNone
#guard bytes three 0 == some (edit three 240 (le 130 8))
#guard bytes (edit (edit three 301 (tag 1)) 430 (pair 44 21)) 0 ==
  some (edit three 240 (le 130 8))
#guard bytes (edit three 200 (pair 4 1)) 400000 ==
  some (edit (edit three 200 (pair 4 1)) 240 (le 130 8))
#guard bytes (book [(801,400001)]) 400000 ==
  some (edit (edit (edit (book [(801,400001)]) 240 (le 130 8 ++ tag 1)) 301 (tag 1))
    430 (pair 0 801))

private def verifyBook (legs : List Pair) (budget : Nat) : Bool := Id.run do
  let d := book legs ++ k 1000 -- trailing extension
  let some (r,next) := settleBook d 115 budget | return false
  let mut expected := edit d 240 (le 130 8 ++ tag 1)
  let mut refunds := 0
  let mut payments := 0
  for (p,i) in legs.zipIdx do
    let off := 300 + 178*i
    let some (sold,usd) := r.fills[i]? | return false
    expected := edit (edit expected (off+1) (tag 1)) (off+130) (pair usd (p.1-sold))
    let some s := readSlot next current i | return false
    refunds := refunds + s.coinRefund
    payments := payments + s.usdOwed
  return next == expected && refunds + r.coin == (legs.map Prod.fst).sum &&
    payments == r.usd && payments <= budget && (settleBook next 130 budget).isNone

#guard verifyBook bids 400000
#guard verifyBook cascade 7
#guard verifyBook (List.replicate 32 (801,400001)) 400000

private def config : Config := {
  coinMint := k 1, marketSlab := k 2, percolatorProgram := k 3, squadsMultisig := k 4
  metadaoFutarchy := k 5, configBump := 250, authorityBump := 251, reservedFloor := 1000000
  baseUnitSavingsBps := 1000, baseUnitSavingsAccount := k 15, buybackBps := 3000 }

private def balance (l s : Nat) : Accounting.InsuranceAssetBalance :=
  ⟨⟨⟨l,l⟩,⟨s,s⟩⟩,l+s,l+s⟩
private def both := balance 750000 750000
private def noPull : Accounting.InsuranceWithdrawalPlan := ⟨0,⟨0,0⟩⟩

#guard splitSurplus config both false == some
  ⟨{config with reservedFloor := 1050000},400000,50000,50000,⟨975000,⟨525000,0⟩⟩⟩
#guard splitSurplus config both true == some ⟨config,0,0,0,noPull⟩
#guard splitSurplus config (balance 300000 400000) false == some ⟨config,0,0,0,noPull⟩
#guard splitSurplus config (balance 600000 400000) false ==
  some ⟨config,0,0,0,⟨100000,⟨0,100000⟩⟩⟩
#guard splitSurplus {config with reservedFloor := max128} both false ==
  some ⟨{config with reservedFloor := max128},0,0,0,noPull⟩
#guard (splitSurplus config (balance 0 max128) false).isNone
#guard (splitSurplus {config with baseUnitSavingsBps := 3000} both false).isNone
#guard (splitSurplus config {both with withdrawable := 0} false).isNone

-- One new surplus atom in each of 100 rounds.
private def tinyRounds : Bool := Id.run do
  let mut c := config
  let mut auction := 0
  let mut savings := 0
  for _ in [0:100] do
    let d := Accounting.balancedInsuranceDomains (c.reservedFloor+1)
    let some s := splitSurplus c (balance d.long d.short) false | return false
    if s.auction + s.savings + s.retained != 1 then return false
    auction := auction + s.auction
    savings := savings + s.savings
    c := s.config
  return auction == 80 && savings == 10 && c.reservedFloor == 1000010 &&
    c.externalSurplusRemainderBps == 0 && c.auctionSplitRemainderBps == 0

#guard tinyRounds

private def prog := k 80
private def a (n : Nat) : Account := { key := k n, owner := Setup.systemProgram }
private def owned (n : Nat) (data : ByteArray) : Account :=
  {a n with owner := prog, writable := true, data}
private def token (n owner mint amount : Nat) : Account := { a n with
  owner := Setup.tokenProgram, writable := true
  data := k mint ++ k owner ++ le amount 8 ++ z 36 ++ tag 1 ++ z 56 }
private def sink := token 19 20 1 0
private def saving := token 15 7 13 0
private def broken := a 19

private def purchase (now : UInt64) (amount : Nat) (extra : List Account)
    (c : Config := config) : Option Purchase := do
  splitPurchase c (← loadBookHeader three) now amount extra

#guard purchase 120 400000 [sink] == some ⟨config,120000,280000⟩
#guard purchase 121 400000 [sink] == some ⟨config,0,400000⟩
#guard purchase 120 400000 [broken] == some ⟨config,0,400000⟩
#guard purchase 120 1 [broken] == some ⟨{config with buybackRemainderBps := 3000},0,1⟩
#guard (purchase 120 1 [a 88]).isNone && (purchase 121 1 []).isNone
#guard (purchase 120 1 [] {config with buybackBps := 0}).isNone
#guard purchase 120 1 [sink] {config with buybackRemainderBps := 7000} ==
  some ⟨config,1,0⟩
#guard purchase 121 1 [sink] {config with buybackRemainderBps := 7000} ==
  some ⟨{config with buybackRemainderBps := 7000},0,1⟩
#guard (purchase 120 max128 [sink]).isNone

-- Full tag-8 fixture. Mock syscalls match the exact seeds. The engine
-- offsets and values are synthetic. Token and book bytes use the real ABI.
private def authSeeds := ["market-0-twap".toUTF8,k 6,tag 251]
private def escSeeds := ["twap_book_escrow".toUTF8,k 6,tag 253]
private def rt : Runtime := {
  program := prog
  find := fun p seeds =>
    if p == k 3 && seeds == ["vault".toUTF8,k 2] then (k 22,241) else (k 99,0)
  create := fun p seeds =>
    if p != prog then none else if seeds == authSeeds then some (k 7)
    else if seeds == escSeeds then some (k 9) else none
  executable := (· == k 3) }

private def side (i : Nat) : AccountWire.SideOffsets :=
  ⟨i,i+16,i+32,i+48,i+64,i+80,i+96,i+112,i+120,i+128,i+129⟩
private def layout : MarketLayout := {
  slots := ⟨128,1024,0,4⟩
  insurance := ⟨16,32,48,⟨⟨0,16,32⟩,⟨48,64,80⟩⟩,1⟩
  mode := 8
  sides := ⟨side 96,side 256⟩ }
private def engine := 464 + 128 + 512
private def market : ByteArray := Id.run do
  let mut d := le 0x5045524356313600 8 ++ le 16 2 ++ tag 1 ++ z (engine+512-11)
  d := edit d 464 (le 1 4 ++ le 1 4)
  d := edit d 480 (pair 1500000 1500000)
  d := edit d (464+128+24) (k 7)
  d := edit d engine (le 750000 16)
  return edit d (engine+48) (le 750000 16)

private def cfg (c : Config := config) := owned 6 ((c.serialize (z 272)).getD .empty)
private def single := book [(400000,400000)]
private def group (c : Config := config) (d : ByteArray := single)
    (slab : ByteArray := market) (amount : Nat := 0) : List Account :=
  [{a 50 with signer := true},cfg c,owned 8 d,a 7,{a 2 with owner := k 3, writable := true, data := slab},
   token 21 22 13 1500000,a 22,a 3,token 18 7 13 amount,token 17 9 13 0,a 9,
   token 16 9 1 400000,{a 1 with writable := true},{a 0 with key := Setup.tokenProgram}]
private def fixture := group config ++ [saving,sink]
private def run (accounts : List Account) (now : UInt64 := 115) (ix : ByteArray := tag 8) :=
  BookExecution.processInstruction rt layout now accounts ix
private def transfers (accounts : List Account) (now : UInt64 := 115) : Option (List ByteArray) := do
  return (← run accounts now).calls.map (·.data)
private def changed (accounts : List Account) : Option (ByteArray × Config) := do
  let [b,c] := (← run accounts).writes | none
  guard (b.key == k 8 && c.key == k 6)
  return (b.data,← Config.deserialize c.data)

private def wd (amount : Nat) := tag 57 ++ le 0 2 ++ le amount 16
private def top (index amount : Nat) := tag 56 ++ le index 2 ++ le amount 16
private def pay (amount : Nat) := tag 3 ++ le amount 8
private def burn (amount : Nat) := tag 8 ++ le amount 8
private def roundFunding := [wd 975000,top 0 525000,pay 50000]

-- e2e_execute_full_four_way_split_composes_in_one_round. A balanced
-- 1.5M insurance ledger needs a gross debit of 975k and long top-up of
-- 525k to retain 525k in each domain after the 450k net withdrawal.
#guard transfers fixture == some (roundFunding ++ [pay 120000,burn 280000,pay 400000])
#guard (run fixture).map (fun p => p.calls.map (·.program)) ==
  some [k 3,k 3,Setup.tokenProgram,Setup.tokenProgram,Setup.tokenProgram,Setup.tokenProgram]
#guard (run fixture).map (fun p => p.calls.map (·.signerSeeds)) ==
  some [authSeeds,authSeeds,authSeeds,escSeeds,escSeeds,authSeeds]
#guard (run fixture).map (fun p => p.calls.map (fun ix => ix.accounts.map Prod.fst)) ==
  some [[k 7,k 2,k 18,k 21,k 22,Setup.tokenProgram],[k 7,k 2,k 18,k 21,Setup.tokenProgram],
    [k 18,k 15,k 7],[k 16,k 19,k 9],[k 16,k 1,k 9],[k 18,k 17,k 7]]
#guard changed fixture == some
  (edit (edit (edit single 240 (le 130 8 ++ tag 1)) 301 (tag 1)) 430 (pair 400000 0),
   {config with reservedFloor := 1050000})
#guard transfers fixture 121 == some (roundFunding ++ [burn 400000,pay 400000])
#guard transfers (group config ++ [saving,broken]) == some (roundFunding ++ [burn 400000,pay 400000])
#guard (run fixture 114).isNone && (run fixture 115 (tag 8 ++ tag 0)).isNone
#guard (run (group config ++ [sink,saving])).isNone && (run (group config ++ [saving])).isNone
#guard (run (group config ++ [saving,a 21])).isNone
#guard (run (group config ++ [token 15 7 1 0,sink])).isNone
#guard (run (group config ++ [token 15 12 13 0,sink])).isNone
#guard (run (group {config with baseUnitSavingsAccount := k 18} ++ [token 18 7 13 0,sink])).isNone
#guard (run (group config single (edit market (464+128+24) (k 42)) ++ [saving,sink])).isNone
#guard (run (group config single market max64 ++ [saving,sink])).isNone
#guard (run (group config (edit single 248 (tag 1)) ++ [saving,sink])).isNone
#guard (run (group config single (edit market 472 (tag 2)) ++ [saving,sink])).isNone
#guard (run (group config single (market.extract 0 512) ++ [saving,sink])).isNone

-- A live exposed market suppresses new insurance pulls. Rolled holdings
-- may still settle; even in that case the protected floor never changes.
private def exposed := edit market (engine+96) (le 1 16)
private def busy := group config single exposed
#guard transfers busy == some []
#guard changed busy == some (edit single 240 (le 130 8),config)
#guard transfers (group config single exposed 400000 ++ [sink]) ==
  some [pay 120000,burn 280000,pay 400000]
#guard transfers (group config single (edit exposed 472 (tag 1)) ++ [saving,sink]) ==
  transfers fixture
#guard transfers (group {config with reservedFloor := max128}) == some []
#guard transfers (group config (book []) ++ [saving]) == some roundFunding
#guard transfers (group config (book [(801,400001)]) ++ [saving]) == some roundFunding

private def replaceAt (xs : List Account) (i : Nat) (a' : Account) :=
  xs.take i ++ [a'] ++ xs.drop (i+1)

-- Addresses the original handler checks before any external operation.
-- Vault token authentication at index 5 remains the Percolator CPI's job.
#guard [1,2,3,4,6,7,8,9,10,11,12,13].all fun i =>
  (run (replaceAt fixture i (a 99))).isNone
#guard (run (replaceAt fixture 0 (a 50))).isNone
#guard (run (replaceAt fixture 1 {(cfg config) with owner := k 33})).isNone
#guard (run (replaceAt fixture 2 {(owned 8 single) with writable := false})).isNone
#guard (run (replaceAt fixture 8 (token 18 9 13 0))).isNone
#guard (run (replaceAt fixture 8 (token 18 7 1 0))).isNone
#guard (run (replaceAt fixture 9 (token 17 7 13 0))).isNone
#guard (run (replaceAt fixture 11 (token 16 9 13 400000))).isNone
#guard (run (replaceAt fixture 2 (owned 8 (edit single 8 (k 61))))).isNone

-- Zero net pull can still restore a skewed legacy floor. Use a gross
-- withdrawal and the opposite-side top-up without opening a new budget.
private def imbalanced := edit (edit (edit market 480 (pair 1000000 1000000))
    engine (le 600000 16)) (engine+48) (le 400000 16)
#guard transfers (group config single imbalanced) == some [wd 100000,top 1 100000]
#guard changed (group config single imbalanced) == some (edit single 240 (le 130 8),config)

-- Follow the projected writes through TwapWire tag 9. A claim releases
-- only that slot. Repeating a claim or re-executing before the last
-- claimant drains the book fails. At the last claim the timer restarts.
private def claim (b c : Account) (i : Nat) (now : UInt64) : Option (Account × List ByteArray) := do
  let accounts := [{a 55 with signer := true},c,b,a 9,token 17 9 13 400000,token 16 9 1 299999,
    token (200+i) (100+i) 13 0,token (300+i) (100+i) 1 0,{a 0 with key := Setup.tokenProgram}]
  let p ← BookExecution.processInstruction rt layout now accounts (tag 9 ++ tag i)
  let [next] := p.writes | none
  return (next,p.calls.map (·.data))

private def claims : Option ByteArray := do
  let input := replaceAt (group config three ++ [saving,sink]) 11 (token 16 9 1 1100000)
  let [b,c] := (← run input).writes | none
  let (b1,p1) ← claim b c 0 117
  guard (p1 == [pay 200000,pay 199999] && (claim b1 c 0 119).isNone)
  let (b2,p2) ← claim b1 c 2 160
  guard (p2 == [pay 100000] && b2.data[248]? == some 1)
  guard ((run (replaceAt (replaceAt input 1 c) 2 b2) 180).isNone)
  let (b3,p3) ← claim b2 c 1 201
  guard (p3 == [pay 200000] && (claim b3 c 1 202).isNone)
  return b3.data
#guard claims == some (edit (book []) 240 (le 216 8))

-- Carry digits remain independently encoded on older, non-custody configs.
private def oldConfig := owned 6 ((config.serialize (z 232)).getD .empty)
#guard changed (replaceAt fixture 1 oldConfig) == changed fixture
#guard (run (replaceAt fixture 1 (owned 6 (oldConfig.data.extract 0 200)))).isNone

end DecisionGov.BookExecutionTests
