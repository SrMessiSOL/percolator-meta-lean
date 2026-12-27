import DecisionGov.GenesisCommon

/-! Distribution's two configuration address formats share the first
    three descriptors. Keep the 11-byte prefix in the caller's scratch
    space, outside the address and bump returned by the PDA syscall. -/
set_option autoImplicit false
namespace DecisionGov.Distribution
open LeanSVM DecisionGov.Adapter

@[inline] def configSeeds (w mintKey authKey windowPtr : Ptr) : SolanaM Unit := do
  storeU64 w 120 0x6e6f635f74736964
  storeU32 w 128 0x676966 -- dist_config
  seed w 0 (w+120) 11
  seed w 16 mintKey 32
  seed w 32 authKey 32
  seed w 48 windowPtr 8

end DecisionGov.Distribution
