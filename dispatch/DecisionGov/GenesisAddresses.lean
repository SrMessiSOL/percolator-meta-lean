import DecisionGov.GenesisCommon
import DecisionGov.GenesisVote

/-! The original vote program uses variable-length seed prefixes. Leave
    the canonical bump at 112 and a signer slice at 136 in a 152-byte buffer.
    The address output at 80 can be reused once the address check succeeds. -/
set_option autoImplicit false
namespace DecisionGov.GenesisVote
open LeanSVM DecisionGov.Adapter

@[inline] def configSeeds (w mintKey poolKey delayPtr startPtr : Ptr) : SolanaM Unit := do
  storeU64 w 120 0x69666e6f635f7667
  storeU8 w 128 0x67 -- gv_config
  seed w 0 (w+120) 9
  seed w 16 mintKey 32
  seed w 32 poolKey 32
  seed w 48 delayPtr 8
  seed w 64 startPtr 8

@[inline] def configPda (w program mintKey poolKey delayPtr startPtr expected : Ptr) : SolanaM Unit := do
  configSeeds w mintKey poolKey delayPtr startPtr
  requirePda w 5 program expected
  seed w 80 (w+112) 1
  seed w 136 w 6

/-- The Rust CPI signs with the stored bump. Canonical address checks on
    instructions that require one are separate from this signer construction. -/
@[inline] def configSigner (w d : Ptr) : SolanaM Unit := do
  configSeeds w (d+8) (d+136) (d+241) (d+249)
  seed w 80 (d+232) 1
  seed w 136 w 6

@[inline] def proposalPda (w program cfgKey distKey expected : Ptr) : SolanaM Unit := do
  storeU64 w 120 0x6f706f72705f7667
  storeU32 w 128 0x6c6173 -- gv_proposal
  seed w 0 (w+120) 11
  seed w 16 cfgKey 32
  seed w 32 distKey 32
  requirePda w 3 program expected
  seed w 48 (w+112) 1
  seed w 136 w 4

@[inline] def ballotPda (w program cfgKey ownerKey expected : Ptr) : SolanaM Unit := do
  storeU64 w 120 0x6f6c6c61625f7667
  storeU8 w 128 0x74 -- gv_ballot
  seed w 0 (w+120) 9
  seed w 16 cfgKey 32
  seed w 32 ownerKey 32
  requirePda w 3 program expected
  seed w 48 (w+112) 1
  seed w 136 w 4

end DecisionGov.GenesisVote
