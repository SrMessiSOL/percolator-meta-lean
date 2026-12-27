import LeanSVM.Compiler.Driver
open Lean LeanSVM.Compiler

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `DecisionGov.Insured}] {}
  match compileEntrypoint env `DecisionGov.Insured.entrypoint with
  | .error reason => throw (IO.userError reason)
  | .ok r =>
    IO.FS.writeBinFile "build/GenesisEscrow.so" r.elfBytes
    IO.println s!"GenesisEscrow.so: {r.elfBytes.size} bytes, {r.insnCount} instructions, {r.stackBytes} bytes of stack"
