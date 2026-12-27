import DecisionGov.Distribution.Impl.Create
import DecisionGov.Distribution.Impl.Allocation
import DecisionGov.Distribution.Impl.Payout

/-! The Rust Distribution program's six opcodes. Keep the variable
    account scan separate from the straight-line handler checks. -/
set_option autoImplicit false
namespace DecisionGov.Distribution
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

@[noinline] def opcode (input : Ptr) : SolanaM UInt8 := do
  let (_, _, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  loadU8 ix.ptr 0

def rows : CheckedDispatch.OpcodeRows :=
  [(0, initConfig), (1, createProposal), (2, appendEntries), (3, sealWinner),
   (4, claim), (5, burnUnclaimed)]

def dispatch (input : Ptr) : SolanaM Unit := do
  let op ← opcode input
  unroll_entry [rows] (CheckedDispatch.selectOp rows Err.invalidInstructionData op input)

end DecisionGov.Distribution
