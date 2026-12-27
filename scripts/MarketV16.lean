import DecisionGov.V16

/- The one-asset fixture in percolator-meta's twap-program/tests/chain.rs. -/
open DecisionGov.V16

private def config (price : UInt64) : InitMarketConfig where
  maxPortfolioAssets := 1
  hMin := 0
  hMax := 10
  initialPrice := price
  minNonzeroMmReq := 599
  minNonzeroImReq := 600
  maintenanceMarginBps := 5000
  initialMarginBps := 5000
  maxTradingFeeBps := 10000
  tradeFeeBaseBps := 0
  liquidationFeeBps := 0
  liquidationFeeCap := 0
  minLiquidationAbs := 0
  maxPriceMoveBpsPerSlot := 4900
  maxAccrualDtSlots := 1
  maxAbsFundingE9PerSlot := 0
  minFundingLifetimeSlots := 1
  maxAccountBSettlementChunks := 1
  maxBankruptCloseChunks := 1
  maxBankruptCloseLifetimeSlots := 1
  publicBChunkAtoms := 10_000_000_000_000_000
  maintenanceFeePerSlot := 0

def main : IO Unit := do
  for price in [0, 1000] do
    let payload := encodeInitMarket (config price)
    IO.println (String.intercalate " " (payload.data.toList.map toString))
