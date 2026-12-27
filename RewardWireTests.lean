import DecisionGov.RewardWire

/-! Independent offset fixtures and deterministic PDA callbacks. -/
set_option autoImplicit false
namespace DecisionGov.RewardWireTests
open RewardWire ControllerWire
private def le := MetaWire.le
private def z (n : Nat) := ByteArray.mk (Array.replicate n 0)
private def put (d : ByteArray) (i : Nat) (b : ByteArray) :=
  d.extract 0 i ++ b ++ d.extract (i+b.size) d.size
private def config : Config := {
  coinMint := 1, distributionProgram := 2, distributionConfig := 3, percolatorProgram := 4
  totalSupply := 10000, feeSupportBps := 80, emissionEndSlot := 999
  insuranceBps := 500, insuranceTotalPoints := 2^124, subledgerProgram := 10, subledgerPool := 11
  marketGroup := 5, freezeSlot := 123, vault := 12, finalizeWindow := 51, backingPool := 13
  extraMarketCount := 2, extraMarkets := [6,7,8], fundingPayerBps := 100
  reservedFrozenFundingPayerTotalPoints := 2^128-1, frozenFundingPayerTotalPoints := 41
  epochAuthority := 99, epochId := 700, emissionStartSlot := 9, rewardSupplyMode := 1
  configKind := 1, extraInsurancePools := [14,15], extraBackingPools := [16,17]
}
private def rawCfg := config.serialize.getD ByteArray.empty
private def legacy := rawCfg.extract 0 823
#guard rawCfg.size == 1449 && rawCfg.extract 0 8 == "RDCONFG1".toUTF8
#guard pk rawCfg 104 == some 4 && readU128 rawCfg 174 == some (2^124)
#guard pk rawCfg 467 == some 6 && pk rawCfg 499 == some 7 && pk rawCfg 531 == some 8
#guard MetaWire.word rawCfg 755 2 == some 100 && readU128 rawCfg 807 == some (2^128-1)
#guard pk rawCfg 823 == some 99 && pk rawCfg 873 == some 14 && pk rawCfg 1161 == some 16
#guard (Config.deserialize rawCfg >>= fun c => c.serialize) == some rawCfg
#guard (Config.deserialize legacy >>= fun c => c.serialize (z 823)) == some legacy
#guard (Config.deserialize legacy).map (fun x => (x.configKind,x.epochAuthority,x.extraBackingPools)) ==
  some (0,0,[])
#guard (Config.deserialize (legacy.push 0)).isNone
#guard (Config.deserialize (rawCfg.extract 0 1448)).isNone
#guard (Config.deserialize (put rawCfg 466 (le 10 1))).isNone
#guard (Config.deserialize (put rawCfg 823 (z 32))).isNone
#guard (Config.deserialize (put rawCfg 871 (le 2 1))).isNone
#guard (Config.deserialize (put rawCfg 872 (le 0 1))).isNone
#guard (Config.deserialize (put rawCfg 872 (le 2 1))).isNone
#guard (Config.deserialize (put rawCfg 0 (le 0 1))).isNone
#guard ({ config with totalSupply := 2^64 } : Config).serialize.isNone
#guard config.serialize (rawCfg.push 37) == some (rawCfg.push 37)
#guard config.marketAllowed 5 && config.marketAllowed 7 && !config.marketAllowed 8
#guard config.marketIndex 6 == some 1 && config.marketAt 2 == some 7 && (config.marketAt 3).isNone
#guard config.poolAllowed 0 14 && !config.poolAllowed 0 16 && config.poolAllowed 1 17
#guard !config.poolAllowed 2 11 && !config.poolAllowed 0 0 && !config.marketAllowed 0
#guard config.frozenCohortPoints 4 == 41 && config.frozenCohortPoints 5 == 0
#guard ((config.cohortPointsMut 8).2 88).reservedFundingPayerTotalPoints == 88

private def stake : Stake := {
  config := 21, owner := 8, backingLedger := 9, recipient := 10, residualSnap := 2^96
  earningsSnap := 7, startSlot := 9, points := 11, bump := 91, cohort := 2, eligibleAccum := 900
  claimed := true, portfolioMarketIndex := 2, portfolioId := 101
}
private def stk := stake.serialize.getD ByteArray.empty
#guard stk.size == 220 && stk.extract 0 8 == "RDSTAKE1".toUTF8
#guard Stake.deserialize stk == some stake
#guard (Stake.deserialize (stk.extract 0 210)).isNone
#guard Stake.deserialize (stk.extract 0 211) == some { stake with portfolioMarketIndex := 0, portfolioId := 0 }
#guard Stake.deserialize (stk.extract 0 212) == some { stake with portfolioId := 0 }
#guard Stake.deserialize (put stk 210 (le 2 1)) == some stake
#guard stake.serialize (stk.extract 0 219) == some (stk.extract 0 219)
#guard stake.serialize (stk.push 33) == some (stk.push 33)
#guard readU128 stk 194 == some 900 && MetaWire.word stk 212 8 == some 101

private def pos := "SUBPOS01".toUTF8 ++ z 64 ++ le 31 8 ++ z 9 ++ le 22 8
private def terminal := "SUBPOS01".toUTF8 ++ z 72 ++ le 49 8 ++ le 1 1 ++ z 9 ++ le 1 1
#guard readSubledgerPrincipal pos == some (31,false) && readSubledgerStartSlot pos == some 22
#guard readTerminalReturnSnapshot pos == some none
#guard readTerminalReturnSnapshot (terminal ++ z 5) == some (some (49,none))
#guard readTerminalReturnSnapshot (terminal ++ le (2^40-1) 5) == some (some (49,some (2^40-2)))
#guard (readTerminalReturnSnapshot terminal).isNone
#guard (readTerminalReturnSnapshot (put (terminal ++ z 5) 80 (z 8))).isNone
#guard !validateSubledgerPosition (put terminal 72 (le 1 1))
#guard !validateSubledgerPosition (put terminal 88 (le 0 1))
#guard !validateSubledgerPosition (put terminal 98 (le 2 1))
#guard !validateSubledgerPosition (pos.extract 0 88)

private def pd : Pda := {
  find := fun seeds p =>
    if seeds == ["rd_portfolio_archive".toUTF8,le 4 32,le 5 32,le 8 32,le 9 32] &&
       p == residualProgram then (keyOfNat 20, 210)
    else if seeds == ["retired-market".toUTF8,le 4 32,le 5 32] && p == controllerProgram then (keyOfNat 21, 211)
    else if seeds == ["market-controller".toUTF8,le 3 32,le 5 32,le 4 32] &&
       p == controllerProgram then (keyOfNat 22, 212)
    else if seeds == ["rd_config".toUTF8,le 1 32] && p == residualProgram then (keyOfNat 23,213)
    else if seeds == ["rd_epoch".toUTF8,le 8 32,le 1 32,le 7 8] && p == residualProgram then (keyOfNat 24,214)
    else if seeds == ["dist_config".toUTF8,le 1 32,le 23 32,le 1000000 8] &&
       p == distributionProgram then (keyOfNat 25,215)
    else (keyOfNat 255,0)
  create := fun _ _ => none
}
private def ac (n : Nat) : Info := { key := keyOfNat n, writable := true }
private def sign (n : Nat) := { ac n with signer := true }
private def port (id : Nat) : Info := { ac 9 with
  owner := keyOfNat 4
  data := le 0x5045524356313600 8 ++ le 16 2 ++ le 2 1 ++ z 5 ++ le 5 32 ++ le 9 32 ++
    le 8 32 ++ le 1 2 ++ le 17 2 ++ le 8 32 ++ z 48 ++ le 1 16 ++ le 2 16 ++ le 3 16 ++
    le 4 16 ++ le 5 16 ++ le 6 16 ++ le 7 16 ++ le id 8 }
private def counters : Counters := ⟨1,2,3,⟨4,6⟩,⟨5,7⟩⟩
private def snap (id : Nat) : Snapshot := ⟨5,9,8,id,counters⟩
private def empty := PortfolioArchive.empty 4 5 8 9
private def archived : PortfolioArchive := ⟨4,5,8,9,counters,1,1⟩
private def account := { ac 20 with owner := residualProgram, data := archived.serialize.getD ByteArray.empty }
private def retired := { ac 21 with
  owner := controllerProgram, data := markerBytes (keyOfNat 4) (keyOfNat 5) }
#guard readPortfolioResidual (port 1).data == some (3,1,2)
#guard readPortfolioFundingFlow (port 1).data == some (4,5,6,7)
#guard readLivePortfolioSnapshot config 9 8 (port 1).data 308 == some (snap 1)
#guard (readLivePortfolioSnapshot config 9 8 (port 0).data 308).isNone
#guard account.data.size == 264 && account.data.extract 0 8 == "RDARCH01".toUTF8
#guard PortfolioArchive.deserialize account.data == some archived
#guard (PortfolioArchive.deserialize (account.data.push 0)).isNone
#guard readU128 account.data 200 == some 5 && readU128 account.data 216 == some 6
#guard empty.addLive (snap 1) == some archived
#guard (empty.addLive (snap 0)).isSome && (empty.totalsWithLive (some (snap 0))).isNone
#guard (archived.addLive (snap 1)).isNone && (archived.addLive (snap 0)).isNone
#guard (archived.addLive { snap 2 with owner := 7 }).isNone
#guard (({ archived with generation := 2^64-1 } : PortfolioArchive).addLive (snap 2)).isNone
#guard (archived.addLive { snap 2 with counters := { counters with received := 2^128-1 } }).isNone
#guard marketIsRetired pd config 5 retired == some true && marketIsRetired pd config 5 (ac 21) == some false
#guard (marketIsRetired pd config 6 retired).isNone
#guard (portfolioTotals pd 308 config 8 (some 2) (port 2) account (some 5) false).map
  (·.counters.received) == some 6
#guard portfolioTotals pd 308 config 8 (some 1) (port 2) account none false == some (snap 1)
#guard portfolioTotals pd 308 config 8 none (port 2) account (some 5) true == some (snap 1)
#guard portfolioTotals pd 308 config 8 none (ac 9) account none false == some (snap 1)
#guard (portfolioTotals pd 308 config 8 (some 0) (port 2) account none false).isNone
#guard (portfolioTotals pd 308 config 8 (some 2) (port 2) account (some 5) true).isNone
#guard (portfolioTotals pd 308 config 8 none (port 1) account none false).isNone
#guard portfolioMarketForStake pd 308 config 211 stake (ac 9) (ac 20) retired == some 5
#guard portfolioMarketForStake pd 308 config 212 stake (ac 9) (ac 20) retired == some 7

private def market := { ac 5 with owner := keyOfNat 4 }
private def program := { ac 4 with executable := true }
private def arch (ctrl target : Info) :=
  archivePortfolio pd 308 500 [sign 8,ctrl,ac 3,target,market,port 1,program,ac 0] ByteArray.empty
#guard (arch (sign 22) (ac 20)).map (·.data) == some account.data
#guard (arch (sign 22) (ac 20)).map (·.calls.length) == some 3
#guard (arch (sign 22) { ac 20 with lamports := 500 }).map (·.calls.length) == some 2
#guard (arch (ac 22) (ac 20)).isNone && (arch (sign 22) account).isNone

private def mint : Info := { ac 1 with
  owner := tokenProgram, data := le 1 4 ++ le 8 32 ++ z 9 ++ le 1 1 ++ z 36 }
private def vault : Info := { ac 30 with
  owner := tokenProgram, data := le 1 32 ++ le 24 32 ++ z 44 ++ le 1 1 ++ z 56 }
private def legacyBody := le 1000 8 ++ le 100 8 ++ le 200 2 ++ le 200 2 ++ le 100 2 ++ le 9 8 ++
  le 11 32 ++ le 12 32 ++ le 5 32 ++ le 1 1 ++ le 6 32
private def initLegacy (body : ByteArray) : Option Config := do
  let result ← RewardWire.init pd 500
    [sign 2,mint,{ key := distributionProgram },ac 25,program,ac 10,ac 23,ac 0,sign 8] body
  Config.deserialize result.data
private def epochBody := le 7 8 ++ le 55 8 ++ le 66 8 ++ z 8 ++ le 500 2 ++ le 150 2 ++ z 4 ++
  le 10 8 ++ le 80 2 ++ le 2 1 ++ le 5 32 ++ le 11 32 ++ le 12 32 ++ le 6 32 ++ le 13 32 ++ le 14 32
private def epoch (now : UInt64) (v : Info) (body : ByteArray) : Option Config := do
  let result ← initRewardEpoch pd 500 now [sign 2,sign 8,mint,program,ac 10,ac 24,v,ac 0] body
  Config.deserialize result.data
#guard (initLegacy legacyBody).map (·.feeSupportBps) == some 80
#guard (initLegacy (legacyBody ++ le 2 2 ++ le 3 2 ++ le 4 2)).map (·.fundingPayerBps) == some 7
#guard (initLegacy (legacyBody.push 1)).isNone
#guard (initLegacy (put legacyBody 127 (le 5 32))).isNone
#guard (epoch 55 vault epochBody).map (·.rewardSupplyMode) == some 1
#guard (epoch 55 vault (put epochBody 24 (le 800 8))).map (·.rewardSupplyMode) == some 0
#guard (epoch 55 vault epochBody).map (fun c => c.poolAllowed 1 14) == some true
#guard (epoch 56 vault epochBody).isNone
#guard (epoch 55 vault (put epochBody 147 (le 5 32))).isNone
#guard (epoch 55 vault (put epochBody 179 (le 12 32))).isNone
#guard (epoch 55 { vault with data := put vault.data 72 (le 1 4) } epochBody).isNone
#guard (epoch 55 vault (epochBody.push 0)).isNone
#guard (RewardWire.processInstruction pd (fun _ => 0) 0 308 [] (le 3 1)).isNone
#guard (takeU16 (le 256 3)) == some (256,z 1)
#guard (takePubkey (le 123 33)) == some (123,z 1)
#guard RewardWire.takeU64 (le 42 9) == some (42,z 1)

end DecisionGov.RewardWireTests
