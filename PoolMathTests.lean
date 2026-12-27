import DecisionGov.PoolMath
open DecisionGov.PoolMath

#guard supportedPoolSize 96 && supportedPoolSize 216 && supportedPoolSize 273
#guard !supportedPoolSize 271 && !supportedPositionSize 119
#guard supportedPositionSize 104 && supportedPositionSize 120
#guard addMod (2^128-2) (2^128-2) (2^128-1) == some (2^128-3,1)
#guard addMod 0 0 0 == none
#guard mintShares 3 0 0 == some 3000000
#guard redeemShares 3000000 3 3000000 == some 3
#guard mintSharesWithVirtualOffset 2 (2^128-1) 0 1 == none
#guard redeemSharesWithVirtualOffset 1 0 0 0 == none
#guard rateSafePoolShareBurn 1 2 3 5 == none
#guard rateSafePoolShareBurn 5 2 2 5 == some 0
#guard rateSafePoolShareBurnWithVirtualOffset 7 9 7 10 0 == some 2
#guard poolTotalSharesAfterExit 1 0 4 2 1 == some 4000000
#guard poolTotalSharesAfterExit 0 0 4 2 1 == some 0
#guard poolTotalSharesAfterExit 0 1 4 2 3 == none
#guard requireBoundedShareRounding 3 3000000 0 0
#guard !requireBoundedShareRounding 3 0 0 0
#guard !requireBoundedShareRoundingWithVirtualOffset 2 1 0 (2^64-1) 10
