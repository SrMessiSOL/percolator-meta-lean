import LeanSVM.Compiler.Driver
open Lean LeanSVM.Compiler

/-- Same entry as the standard, non-certified lean-svm build command. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Percolator.GovernanceModule}] {}
  let (entry,path) ← match args with
    | [] => pure (`Percolator.GovernanceModule.entrypoint, "build/DecisionGov.so")
    | ["dispatch"] => pure (`Percolator.GovernanceModule.dispatch, "build/dispatch-profile/governance_module.so")
    | _ => throw (IO.userError "expected dispatch or no arguments")
  match compileEntrypoint env entry with
  | .error reason => throw (IO.userError reason)
  | .ok r =>
    IO.FS.writeBinFile path r.elfBytes
    IO.println s!"{path}: {r.elfBytes.size} bytes, {r.insnCount} instructions, {r.stackBytes} bytes of stack"
