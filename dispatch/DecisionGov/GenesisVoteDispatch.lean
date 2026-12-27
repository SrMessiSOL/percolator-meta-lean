import DecisionGov.GenesisCreate
import DecisionGov.GenesisRetire

/-! All seven opcodes of the pinned Genesis Vote program. Tag 1 is reserved.
    Keep the variable-length scan separate from the per-opcode bodies. -/
set_option autoImplicit false
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

@[noinline] def genesisOpcode (input : Ptr) : SolanaM UInt8 := do
  let (_, _, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  loadU8 ix.ptr 0

def combinedRows : CheckedDispatch.OpcodeRows :=
  [(0, initConfig), (2, registerProposal), (3, vote), (4, trigger), (5, dispatch),
   (6, dispatch), (7, retireTerminalBallot)]

def combined (input : Ptr) : SolanaM Unit := do
  let op ← genesisOpcode input
  unroll_entry [combinedRows] (CheckedDispatch.selectOp combinedRows Err.invalidInstructionData op input)

end DecisionGov.GenesisVote
