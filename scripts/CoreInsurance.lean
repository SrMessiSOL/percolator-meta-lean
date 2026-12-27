import LeanSVM.Verify.DispatchRows
import Percolator.Core.Impl.InitDex
import Percolator.Core.Impl.CreateMarket
import Percolator.Core.Impl.Deposit
import Percolator.Core.Impl.PotPayout

/-!
Local fixture using just the four original Core handlers involved in a
Genesis insurance test. Dispatch follows Percolator/Core/Program.lean at
8504f03c9fceba94c1f2bf6dcb0d2b74b3236329 (Apache-2.0). No trade or
settlement handler is exposed. This binary cannot operate a perps market.
-/
set_option autoImplicit false
namespace Percolator.Core
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator Percolator.Core.Impl

def initDexBodyFixture (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createAccountEntry (.token dexVault) initDex (input := input))

def initDexFixture (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly InitDexAcc.count initDexBodyFixture (input := input)

def createMarketFixture (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly CreateMarket.create LeanSVM.getClockSlot PErr.aliasedAccounts input

def depositFixture (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly Deposit.insurance LeanSVM.getClockSlot PErr.aliasedAccounts input

def withdrawFixture (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly PotPayout.insurance LeanSVM.getClockSlot PErr.aliasedAccounts input

def fixtureRows : OpcodeRows :=
  [(IxOp.initDex, initDexFixture), (IxOp.createMarket, createMarketFixture),
   (IxOp.depositInsurance, depositFixture), (IxOp.withdrawInsurance, withdrawFixture)]

def insuranceFixture (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows fixtureRows Err.invalidInstructionData input)

end Percolator.Core
