import LeanSVM.Compiler.Driver
open Lean LeanSVM.Compiler

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (mod, entry, file) ← match args with
    | ["subledger"] => pure (`DecisionGov.SubledgerProgram, `DecisionGov.SubledgerProgram.entrypoint, "Subledger")
    | ["twap"] => pure (`DecisionGov.TwapProgram, `DecisionGov.TwapProgram.entrypoint, "Twap")
    | ["market"] => pure (`DecisionGov.MarketProgram, `DecisionGov.MarketProgram.entrypoint, "Market")
    | ["insurance-pool"] => pure (`DecisionGov.InsuranceProgram, `DecisionGov.InsuranceProgram.entrypoint, "InsurancePool")
    | ["initprobe"] => pure (`DecisionGov.InitProbeProgram, `DecisionGov.InitProbeProgram.entrypoint, "InitProbe")
    | _ => throw (IO.userError "expected subledger, twap, market, insurance-pool or initprobe")
  let env ← importModules #[{module := mod}] {}
  match compileEntrypoint env entry with
  | .error reason => throw (IO.userError reason)
  | .ok r =>
    IO.FS.writeBinFile s!"build/{file}.so" r.elfBytes
    IO.println s!"{file}.so: {r.elfBytes.size} bytes, {r.insnCount} instructions, {r.stackBytes} bytes of stack"
