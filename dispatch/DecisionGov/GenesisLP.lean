import DecisionGov.GenesisLPAward
import DecisionGov.GenesisLPNet
import DecisionGov.GenesisLPMarket
import DecisionGov.GenesisLPPayout
import DecisionGov.GenesisLPStake

/-! Genesis LP custody. Op 3 is the only handoff to governance.
    Market CPIs use socialitehermit/percolator-futarchy at 3ad2b5e.
    This is a separate program from the MetaDAO governance adapter. -/
set_option autoImplicit false
namespace DecisionGov.GenesisLP
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def initEntry (p : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Register.Init.count Register.bindBook Err.invalidArgument p

def claimEntry (p : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Award.Claim.count Award.claimAward Err.invalidArgument p

def netEntry (p : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Net.Credit.count Net.creditNet Err.invalidArgument p

def openEntry (p : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Market.Launch.count Market.seedMarket Err.invalidArgument p

def baseEntry (p : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Exit.Redeem.count Exit.redeemBase Err.invalidArgument p

def quoteEntry (p : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Exit.Redeem.count Exit.redeemQuote Err.invalidArgument p

def rows : CheckedDispatch.OpcodeRows :=
  [(0, initEntry), (1, claimEntry), (2, netEntry), (3, openEntry),
   (4, baseEntry), (5, quoteEntry), (6, createOrder), (7, executeOrder),
   (8, Stake.openCampaign), (9, Stake.pledge), (10, Stake.release)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end DecisionGov.GenesisLP
