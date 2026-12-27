import LeanSVM.Compiler.Driver
open Lean LeanSVM.Compiler

/-- Same entry as the standard, non-certified lean-svm build command. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Percolator.GovernanceModule}] {}
  match compileEntrypoint env `Percolator.GovernanceModule.entrypoint with
  | .error reason => throw (IO.userError reason)
  | .ok r =>
    IO.FS.writeBinFile "build/DecisionGov.so" r.elfBytes
    IO.println s!"DecisionGov.so: {r.elfBytes.size} bytes, {r.insnCount} instructions, {r.stackBytes} bytes of stack"
