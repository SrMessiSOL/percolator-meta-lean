import LeanSVM.Compiler.Driver
import LeanSVM.SBPF.ElfReadback
open Lean
namespace LeanSVM.Compiler
open ProgramRefinement OptimizeProofs

/-- Reproduce the upstream instruction stream before the optional peephole pass.
    Keeps the normal spill and translation gates. Does not issue a certificate.
    The caller checks the actual artifact against the upstream SHA-256. -/
def emitForComparison (env : Environment) (n : Name) : Except String ByteArray := do
  let raw ← lowerEntrypoint env n
  if let some reason := compileGate true raw then throw reason
  unless certifyLoweredProg raw do throw "invalid lowered program"
  let (ir, cert) := optimizeProgramWithCert raw
  unless validateOptProgram raw ir cert do throw "optimizer validation failed"
  validateProgramCFG ir
  let first := buildFuncCert ir.entry
  let helpers := ir.helpers.toList.map buildFuncCert
  validateFuncAlloc ir.entry first.alloc
  for (fn, info) in ir.helpers.toList.zip helpers do
    validateFuncAlloc fn info.alloc
  unless validateProgramRefinement ir first helpers do throw "refinement validation failed"
  let mut code := generateFuncCodeWithAlloc ir.entry first.alloc
  for (fn, info) in ir.helpers.toList.zip helpers do
    code := code ++ generateFuncCodeWithAlloc fn info.alloc
  validateSbpfProgram n.toString code ir.rodata.size
  let (binary, _) ← SBPF.emitElf code ir.rodata
  let text ← SBPF.assemble code (if ir.rodata.size > 0 then 8 else 0) ir.rodata.size
  validateRodataCert ir.entry.name ir raw.rodataTables
  verifyCertifiedElfBytes binary text.bytes ir.rodata raw.rodataTables
  return binary

end LeanSVM.Compiler
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Percolator.IncentivesModule}] {}
  match LeanSVM.Compiler.emitForComparison env `Percolator.IncentivesModule.entrypoint with
  | .error reason => throw (IO.userError reason)
  | .ok binary =>
    IO.FS.writeBinFile "build/incentives_module.so" binary
    IO.println s!"Pre-peephole Incentives program, {binary.size} bytes"
