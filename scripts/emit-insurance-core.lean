import LeanSVM.Compiler.Driver
open Lean LeanSVM.Compiler

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `scripts.CoreInsurance}] {}
  match compileEntrypoint env `Percolator.Core.insuranceFixture with
  | .error reason => throw (IO.userError reason)
  | .ok r =>
    IO.FS.writeBinFile "build/CoreInsurance.so" r.elfBytes
    IO.println s!"CoreInsurance.so: {r.elfBytes.size} bytes, {r.insnCount} instructions, {r.stackBytes} bytes of stack"
