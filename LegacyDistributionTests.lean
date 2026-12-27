import DecisionGov.LegacyDistribution

/-! Tagged Rust distributor instruction vectors, independent of GenesisEscrow. -/
set_option autoImplicit false
namespace DecisionGov.LegacyDistributionTests
open LegacyDistribution MetaWire

private def mint : Mint := { key := 9, supply := 1000, mintRevoked := true, freezeRevoked := true }
private def vault : TokenAccount := { key := 10, owner := 11, mint := 9, amount := 1000 }
private def dest : TokenAccount := { key := 21, owner := 7, mint := 9, amount := 20 }
private def initIx (window supply : Nat) := le 0 1 ++ le window 8 ++ le supply 8
private def createIx (id cap : Nat) := le 1 1 ++ le id 8 ++ le cap 4
private def appendIx (n : Nat) (entries : ByteArray) := le 2 1 ++ le n 4 ++ entries
private def item (owner amount : Nat) := le owner 32 ++ le amount 8
private def pull (i : Nat) := le 4 1 ++ le i 4
private def init := initConfig 11 12 254 true mint vault (initIx 20 1000)
private def created := init.bind fun s => createProposal s 13 (some 14) (createIx 1 5)
private def append (ix : ByteArray) := created.bind fun s => appendEntries s 13 (some 14) ix
private def first := append (appendIx 2 (item 7 100 ++ item 8 300))
private def both := do
  let s ← first
  let s ← appendEntries s 13 (some 14) (appendIx 1 (item 7 200))
  let s ← createProposal s 15 (some 16) (createIx 2 1)
  appendEntries s 15 (some 16) (appendIx 1 (item 7 1000))
private def won := both.bind fun s => sealWinner s 13 50 (some 12) (le 3 1)
private def paid := won.bind fun s => claim s 13 10 50 (some 7) dest (pull 2)
private def twice := paid.bind fun p => claim p.1 13 10 69 (some 7) p.2 (pull 0)
private def burned := twice.bind fun p => burnUnclaimed p.1 10 9 70 true (le 5 1)

#guard (initConfig 11 12 254 true mint vault (initIx 0 1000)).isNone
#guard (initConfig 11 12 254 false mint vault (initIx 20 1000)).isNone
#guard (initConfig 11 12 254 true mint vault (initIx 20 999)).isNone
#guard (initConfig 11 12 254 true mint vault (initIx 20 1000 ++ le 0 1)).isNone
#guard (initConfig 11 12 254 true { mint with mintRevoked := false } vault (initIx 20 1000)).isNone
#guard (initConfig 11 12 254 true { mint with freezeRevoked := false } vault (initIx 20 1000)).isNone
#guard (initConfig 11 12 254 true mint { vault with amount := 999 } (initIx 20 1000)).isNone
#guard (initConfig 11 12 254 true mint { vault with owner := 3 } (initIx 20 1000)).isNone
#guard (initConfig 11 12 254 true mint { vault with spl := false } (initIx 20 1000)).isNone
#guard (init.bind configBytes).bind (deserialize .distribution) == some [9,10,12,20,1000,0,0,254]
#guard (init.bind fun s => createProposal s 13 none (createIx 1 1)).isNone
#guard (init.bind fun s => createProposal s 13 (some 14) (createIx 1 0)).isNone
#guard (init.bind fun s => createProposal s 13 (some 14) (createIx 1 10001)).isNone
#guard (created.bind fun s => createProposal s 15 (some 14) (createIx 1 1)).isNone
#guard (created.bind fun s => createProposal s 13 (some 14) (createIx 2 1)).isNone
#guard (created.bind fun s => proposal s 13).map fundedSize == some 304
#guard (created.bind fun s => proposalBytes s 13).map ByteArray.size == some 104
#guard append (appendIx 0 ByteArray.empty) == created
#guard (append (appendIx 1 (item 0 1))).isNone
#guard (append (appendIx 2 (item 8 50 ++ item 7 0))).isNone
#guard (append (appendIx 2 (item 8 500 ++ item 7 501))).isNone
#guard (append (appendIx 2 (item 8 50))).isNone
#guard (append (appendIx 1 (item 8 50 ++ le 0 1))).isNone
#guard (created.bind fun s => appendEntries s 13 (some 15) (appendIx 1 (item 7 20))).isNone
#guard (created.bind fun s => sealWinner s 13 50 (some 12) (le 3 1)).isNone
#guard (first.bind fun s => proposalBytes s 13).map ByteArray.size == some 184
#guard (both.bind fun s => proposalBytes s 13).map ByteArray.size == some 224
#guard (both.bind fun s => appendEntries s 15 (some 16) (appendIx 1 (item 7 1))).isNone
#guard (both.bind fun s => sealWinner s 13 50 (some 14) (le 3 1)).isNone
#guard (both.bind fun s => sealWinner s 13 50 (some 12) (le 3 2)).isNone
#guard (both.bind fun s => claim s 13 10 50 (some 7) dest (pull 0)).isNone
#guard (both.bind fun s => burnUnclaimed s 10 9 100 true (le 5 1)).isNone
#guard (won.bind configBytes).bind (deserialize .distribution) == some [9,10,12,20,1000,13,50,254]
#guard ((won.bind fun s => proposalBytes s 13).bind (deserialize .header)) ==
  some [11,1,14,5,3,600,1]
#guard (won.bind fun s => sealWinner s 15 55 (some 12) (le 3 1)).isNone
#guard (won.bind fun s => createProposal s 17 (some 14) (createIx 3 2)).isNone
#guard (won.bind fun s => appendEntries s 15 (some 16) (appendIx 0 ByteArray.empty)).isNone
#guard (won.bind fun s => claim s 15 10 50 (some 7) dest (pull 0)).isNone
#guard (won.bind fun s => claim s 13 10 50 none dest (pull 0)).isNone
#guard (won.bind fun s => claim s 13 10 50 (some 8) dest (pull 0)).isNone
#guard (won.bind fun s => claim s 13 10 50 (some 7) { dest with owner := 8 } (pull 0)).isNone
#guard (won.bind fun s => claim s 13 10 50 (some 7) { dest with mint := 8 } (pull 0)).isNone
#guard (won.bind fun s => claim s 13 10 50 (some 7) { dest with initialized := false } (pull 0)).isNone
#guard (won.bind fun s => claim s 13 10 50 (some 7) dest (pull 3)).isNone
#guard (won.bind fun s => claim s 13 11 50 (some 7) dest (pull 0)).isNone
#guard (won.bind fun s => claim s 13 10 70 (some 7) dest (pull 0)).isNone
#guard (won.bind fun s => claim s 13 10 69 (some 7) dest (pull 0 ++ le 0 1)).isNone
#guard (paid.map fun p => (p.1.vault.amount, p.2.amount)) == some (800,220)
#guard (paid.bind fun p => claim p.1 13 10 52 (some 7) p.2 (pull 2)).isNone
#guard (twice.map fun p => (p.1.vault.amount, p.2.amount)) == some (700,320)
#guard ((twice.bind fun p => proposalBytes p.1 13).map fun d => d.extract 104 d.size)
  == some (item 7 0 ++ item 8 300 ++ item 7 0)
#guard (twice.bind fun p => burnUnclaimed p.1 10 9 69 true (le 5 1)).isNone
#guard (twice.bind fun p => burnUnclaimed p.1 10 9 70 false (le 5 1)).isNone
#guard (twice.bind fun p => burnUnclaimed p.1 10 8 70 true (le 5 1)).isNone
#guard (burned.map fun s => (s.vault.amount, s.mint.supply, s.supply)) == some (0,300,1000)
#guard (burned.bind fun s => burnUnclaimed s 10 9 71 true (le 5 1)) == burned
#guard (burned.bind fun s => proposalBytes s 13) == (twice.bind fun p => proposalBytes p.1 13)

private def max64 := 2^64 - 1
private def late := both.bind fun s => sealWinner s 13 (max64 - 2) (some 12) (le 3 1)
#guard late.map deadline == some max64
#guard (late.bind fun s => claim s 13 10 (max64-1) (some 7) dest (pull 0)).isSome
#guard (late.bind fun s => claim s 13 10 max64 (some 7) dest (pull 0)).isNone
#guard (late.bind fun s => burnUnclaimed s 10 9 max64 true (le 5 1)).isSome

private def large := do
  let s ← initConfig 11 12 254 true { mint with supply := max64 }
    { vault with amount := max64 } (initIx 20 max64)
  createProposal s 13 (some 14) (createIx max64 10000)
#guard (large.bind fun s => proposal s 13).map fundedSize == some 400104
#guard (large.bind fun s => appendEntries s 13 (some 14) (appendIx 2
  (item 7 max64 ++ item 7 1))).isNone

private def batch (n : Nat) : ByteArray :=
  appendIx n ((List.range n).foldl (fun acc _ => acc ++ item 7 1) ByteArray.empty)
#guard (large.bind fun s => appendEntries s 13 (some 14) (batch 257)).isNone
#guard (large.bind fun s => appendEntries s 13 (some 14) (batch 256)).isSome

-- Supplied PDA facts for these specific test accounts. No mint-only path.
private def withAuthority := ["dist_config".toUTF8, le 9 32, le 12 32]
private def withWindow := withAuthority ++ [le 20 8]
private def canonical : FindPda := fun seeds =>
  if seeds == withWindow then some (11,254)
  else if seeds == ["dist_proposal".toUTF8, le 11 32, le 1 8] then some (13,253)
  else none
private def legacy : FindPda := fun seeds =>
  if seeds == withAuthority then some (11,254) else none
private def obsolete : FindPda := fun seeds =>
  if seeds == ["dist_config".toUTF8, le 9 32] then some (11,254) else none

#guard init.bind (configSeedVersion canonical) == some .claimWindow
#guard init.bind (configSeedVersion legacy) == some .authority
#guard (init.bind (configSeedVersion obsolete)).isNone
#guard (init.bind fun s => configSeedVersion canonical { s with bump := 251 }).isNone
#guard (init.bind fun s => configSeedVersion canonical { s with key := 15 }).isNone
#guard (init.bind fun s => configSeedVersion canonical { s with window := 19 }).isNone
#guard init.bind (invokeConfigSigned canonical) == some (withWindow ++ [le 254 1])
#guard init.bind (invokeConfigSigned legacy) == some (withAuthority ++ [le 254 1])
#guard (init.bind (invokeConfigSigned obsolete)).isNone
#guard createPdaRobust 77 168 5 100 true true ==
  some [.transfer 95, .allocate 168, .assign 77]
#guard createPdaRobust 77 104 100 100 true true == some [.allocate 104, .assign 77]
#guard createPdaRobust 77 104 300 100 true true == some [.allocate 104, .assign 77]
#guard (createPdaRobust 77 168 0 100 false true).isNone
#guard (createPdaRobust 77 168 0 100 true false).isNone

private def accounts : Accounts := .init 11 12 254 true mint vault
private def dispatch := processInstruction canonical
private def viaTags := do
  let (s, _) ← dispatch none accounts 1 (initIx 20 1000)
  let (s, _) ← dispatch (some s) (.proposal 13 (some 14)) 2 (createIx 1 5)
  let (s, _) ← dispatch (some s) (.proposal 13 (some 14)) 3 (appendIx 1 (item 7 300))
  let (s, _) ← dispatch (some s) (.proposal 13 (some 12)) 50 (le 3 1)
  let (s, some recipient) ← dispatch (some s) (.claim 13 10 (some 7) dest) 51 (pull 0) | none
  let (s, _) ← dispatch (some s) (.burn 10 9 true) 70 (le 5 1)
  return (recipient.amount, s.mint.supply, s.vault.amount)

#guard viaTags == some (320,300,0)
#guard (dispatch none accounts 0 ByteArray.empty).isNone
#guard (dispatch init accounts 1 (initIx 20 1000)).isNone
#guard (dispatch init (.proposal 13 (some 14)) 1 (le 6 1)).isNone
#guard (dispatch init (.proposal 15 (some 14)) 1 (createIx 1 5)).isNone
#guard (dispatch won (.burn 10 9 true) 51 (pull 0)).isNone
#guard (processInstruction legacy none accounts 1 (initIx 20 1000)).isNone
#guard (processInstruction legacy won (.claim 13 10 (some 7) dest) 51 (pull 0)).isSome
#guard (processInstruction obsolete won (.claim 13 10 (some 7) dest) 51 (pull 0)).isNone
#guard (processInstruction obsolete won (.burn 10 9 true) 70 (le 5 1)).isNone
#guard (processInstruction (fun _ => none) burned (.burn 10 9 true) 71 (le 5 1)).isSome

end DecisionGov.LegacyDistributionTests
