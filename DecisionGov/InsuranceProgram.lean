import DecisionGov.InsuranceCustody

set_option autoImplicit false
namespace DecisionGov.InsuranceProgram
open LeanSVM

def dispatch (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 9 then return ← InsuranceSetup.init input
  if n == 4 then return ← InsuranceSetup.accept input
  if n == 7 then return ← InsuranceCustody.transfer input
  InsurancePoolProgram.flow input

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end DecisionGov.InsuranceProgram
