import LeanSVM.Compiler.Driver
open Lean LeanSVM.Compiler

/-- Same entry as the standard, non-certified lean-svm build command. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (source,entry,path) ← match args with
    | [] => pure (`Percolator.GovernanceModule, `Percolator.GovernanceModule.entrypoint, "build/DecisionGov.so")
    | ["dispatch"] => pure (`Percolator.GovernanceModule, `Percolator.GovernanceModule.dispatch,
        "build/dispatch-profile/governance_module.so")
    | ["genesis-vote"] => pure (`DecisionGov.GenesisVoteDispatch, `DecisionGov.GenesisVote.combined, "build/GenesisVote.so")
    | ["distribution"] => pure (`DecisionGov.Distribution.Program, `DecisionGov.Distribution.dispatch, "build/Distribution.so")
    | _ => throw (IO.userError "expected dispatch, genesis-vote, distribution or no arguments")
  let env ← importModules #[{module := source}] {}
  match compileEntrypoint env entry with
  | .error reason => throw (IO.userError reason)
  | .ok r =>
    IO.FS.writeBinFile path r.elfBytes
    IO.println s!"{path}: {r.elfBytes.size} bytes, {r.insnCount} instructions, {r.stackBytes} bytes of stack"
