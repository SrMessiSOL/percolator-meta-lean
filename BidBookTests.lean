import DecisionGov.BidBook

/-!
Host-model checks for the refund, replacement, caller and rotation cases
in twap/tests/twap.rs. The deterministic fixture checks the seed order and
program keys and returns sample addresses. No actual Solana PDA computation.
-/
set_option autoImplicit false
namespace DecisionGov.BidBookTests
open Twap
open V16 (Pubkey)

private def k := bidderKey
private def raw (n : Nat) := ByteArray.mk (k n).toArray
private def find : FindAddress := fun seeds program =>
  if seeds == ["market-0-twap".toUTF8, raw 4] then
    if program == k 3 then (k 5, 254) else if program == k 13 then (k 15, 250) else (k 0, 0)
  else if seeds == ["bid-escrow".toUTF8, raw 1] && program == k 3 then (k 21, 240)
  else if seeds == ["bid-escrow".toUTF8, raw 2] && program == k 3 then (k 22, 240)
  else if seeds == [raw 21, raw 10, raw 11] && program == associatedTokenProgramId then (k 31, 241)
  else if seeds == [raw 22, raw 10, raw 11] && program == associatedTokenProgramId then (k 32, 242)
  else (k 0, 0)

private def chain : TwapAuthorityChain := ⟨k 1, k 2, k 3, k 4, k 5, 254⟩
private def accounts : TwapWithdrawAccounts := ⟨k 6, k 4, k 7, k 8, k 9, k 10⟩
private def cfg : TwapProgramConfig := ⟨chain, k 2, 1, 8_000, accounts⟩
private def pool : Market0Insurance := ⟨600, 0, 280, 8_000⟩
private def schedule : Schedule := ⟨100, 200, 320, 50, 2, 8_000⟩
private def program : ReusableTwapProgram := ⟨cfg, State.new schedule⟩
private def request : PermissionlessBuyBurnRequest := ⟨k 99, 150, accounts, some (k 12)⟩
private def bids : List Bid := [⟨1, 300, 100, 0, 0⟩, ⟨2, 200, 200, 0, 0⟩]
private def moved := program.acceptBidsPermissionlessly request pool bids
#guard TwapAuthorityChain.new find (k 1) (k 2) (k 3) (k 4) == some chain
#guard (TwapAuthorityChain.new find (k 0) (k 2) (k 3) (k 4)).isNone
#guard chain.pdaBumpSeed.toList == [254]
#guard TwapProgramConfig.initialize chain (k 2) 1 accounts == some cfg
#guard (TwapProgramConfig.initialize chain (k 1) 1 accounts).isNone
#guard (TwapProgramConfig.initialize chain (k 2) 2 accounts).isNone
#guard (TwapProgramConfig.initializeWithBuyBurnBps chain (k 2) 1 10_001 accounts).isNone
#guard (cfg.reconfigureDomain (k 2) 0).map (·.domain) == some 0
#guard (cfg.reconfigureDomain (k 1) 0).isNone
#guard (cfg.reconfigureSurplusBuyBurnBps (k 2) 7_000).map (·.bps) == some 7_000
#guard (cfg.reconfigureSurplusBuyBurnBps (k 1) 7_000).isNone
#guard (cfg.reconfigureSurplusBuyBurnBps (k 2) 10_001).isNone
#guard (cfg.percolatorWithdrawAccounts { accounts with marketVaultToken := k 0 }).isNone
#guard (cfg.percolatorWithdrawAccounts { accounts with marketVaultToken := k 42 }).isNone
#guard (ReusableTwapProgram.initializeMarket0Default cfg 10 pool).map (·.state.schedule.endSlot) ==
  some 90_010
#guard ReusableTwapProgram.initializeWithSchedule cfg schedule == some program
#guard (ReusableTwapProgram.initializeWithSchedule cfg { schedule with bps := 7_000 }).isNone
#guard (program.acceptBidsPermissionlessly { request with caller := k 0 } pool bids).isNone
#guard (program.acceptBidsPermissionlessly request { pool with bps := 7_000 } bids).isNone
#guard (program.acceptBidsPermissionlessly request pool []).map (·.2.withdrawIx) == some none
#guard moved.map (fun x => (x.1.pulledFromInsurance, x.1.burnedCoinAtoms)) == some (160, 360)
#guard moved.bind (·.2.withdrawIx) ==
  some (V16.withdrawInsuranceDomainIx ⟨k 6, k 5, k 4, k 7, k 8, k 9, k 10⟩ (some (k 12)) 1 160)
private def rotated := moved.bind fun x =>
  x.1.rotateTwapProgram find (k 2) (k 13) { accounts with twapPdaCollateralToken := k 17 }
#guard rotated.map Prod.snd == some ⟨k 4, k 3, k 5, k 13, k 15⟩
#guard rotated.map (·.1.state) == moved.map (·.1.state)
#guard (rotated.bind fun x => x.1.config.percolatorWithdrawAccounts accounts).isNone
#guard (program.rotateTwapProgram find (k 2) (k 3) accounts).isNone
#guard (program.rotateTwapProgram find (k 1) (k 13) accounts).isNone

private def ata (i : Nat) : BidRefundAtaSnapshot :=
  { address := k (30+i), tokenOwner := k (20+i), accountOwner := k 10, mint := k 11 }
private def empty : BidBook := ⟨k 11, k 10, k 3, Vector.replicate maxBids none⟩
private def bid : Bid := ⟨1, 100, 50, 0, 0⟩
private def placed := empty.placeBid find bid (k 1) (ata 1) none
#guard BidRefundAtaSnapshot.validFor find (k 1) (k 11) (k 10) (k 3) == some (ata 1)
#guard BidBook.new (k 11) (k 10) (k 3) == some empty
#guard (BidBook.new (k 11) (k 0) (k 3)).isNone
#guard placed.map Prod.snd == some ⟨0, none⟩
#guard (empty.placeBid find bid (k 2) (ata 1) none).isNone
#guard (empty.placeBid find bid (k 1) (ata 2) none).isNone
#guard (empty.placeBid find { bid with filled := 1 } (k 1) (ata 1) none).isNone
#guard (empty.placeBid find bid (k 1) { ata 1 with delegate := some (k 1) } none).isNone
#guard (empty.placeBid find bid (k 1) { ata 1 with closeAuthority := some (k 1) } none).isNone
#guard (empty.placeBid find bid (k 1) { ata 1 with closeAuthority := some (k 21) } none).isSome
#guard (placed.bind fun x => x.1.placeBid find bid (k 1) (ata 1) none).isNone
#guard (placed.bind fun x => x.1.closeBidEscrow find (k 1) (k 1)).isNone
#guard (placed.bind fun x => x.1.withdrawBid find (k 1) (k 2) (ata 1)).isNone
#guard (placed.bind fun x => x.1.withdrawBid find (k 1) (k 1) { ata 1 with isFrozen := true }).isNone
private def withdrawn := placed.bind fun x => x.1.withdrawBid find (k 1) (k 1) (ata 1)
#guard withdrawn == some (empty, ⟨k 1, k 31, 100, 50⟩)
#guard (withdrawn.bind fun x => x.1.closeBidEscrow find (k 1) (k 1)) == some (k 31)
#guard (empty.closeBidEscrow find (k 1) (k 2)).isNone

-- The first of two equally weak bids loses. The original 80/40 offer has
-- 40/20 remaining. Its remainder is returned or burned exactly once.
private def weak : BidBookEntry := ⟨⟨1, 80, 40, 20, 40⟩, ata 1⟩
private def full : BidBook :=
  { empty with bids := Vector.ofFn fun i =>
      if i.val = 3 then some weak
      else some ⟨⟨i.val + 100, if i.val = 4 then 20 else 30, 10, 0, 0⟩, ata 1⟩ }
private def incoming : Bid := ⟨2, 21, 10, 0, 0⟩
#guard full.weakestActiveBid == some (3, weak)
#guard (full.placeBid find { incoming with coin := 20 } (k 2) (ata 2) (some (ata 1))).isNone
#guard (full.placeBid find incoming (k 2) (ata 2) none).isNone
#guard (full.placeBid find incoming (k 2) (ata 2) (some (ata 2))).isNone
#guard (full.placeBid find incoming (k 2) (ata 2) (some (ata 1))).map Prod.snd ==
  some ⟨3, some ⟨k 1, some (k 31), 40, 0, 20⟩⟩
#guard (full.placeBid find incoming (k 2) (ata 2) (some { ata 1 with isFrozen := true })).map Prod.snd ==
  some ⟨3, some ⟨k 1, none, 0, 40, 20⟩⟩
#guard (full.withdrawBid find (k 1) (k 1) (ata 1)).map Prod.snd == some ⟨k 1, k 31, 40, 20⟩

end DecisionGov.BidBookTests
