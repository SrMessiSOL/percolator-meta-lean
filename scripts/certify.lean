import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.DataLenBoundsCertify

/-! Strict build for the two programs at the governance interface. Use the
    same driver and read-bounds report as the pinned lean-svm build --certify.
    No compatibility path. Only the certified pre-peephole bytes are written. -/
open Lean LeanSVM.Compiler

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (source, entry, file) ← match args with
    | ["governance", "--certify"] =>
      pure (`Percolator.GovernanceModule, `Percolator.GovernanceModule.dispatch, "governance_module.so")
    | ["incentives", "--certify"] =>
      pure (`Percolator.IncentivesModule, `Percolator.Incentives.entry, "incentives_module.so")
    | _ => throw (IO.userError "expected governance or incentives followed by --certify")
  let env ← importModules #[{module := source}] {}
  match compileEntrypointCertifiedWith .strict env entry with
  | .error reason => throw (IO.userError reason)
  | .ok r =>
    unless r.translationValid && r.lowerValid && r.optValid && r.refinementValid &&
        r.elfBytes == r.prePeepholeElf do
      throw (IO.userError s!"Incomplete strict certificate for {entry}")
    let out := System.FilePath.mk "build/dispatch-profile" / file
    IO.FS.writeBinFile out r.elfBytes
    IO.println r.formatCertStats
    IO.println (DataLenBounds.readBoundsStatus r.optProg)
    IO.println s!"  output       : {out}"
