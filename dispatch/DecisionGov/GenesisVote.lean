import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Svm.AccountsMacro
import DecisionGov.AccountKeys

/-! Read-only Genesis Vote instructions from the Rust genesis-vote program.
    The second role is a ProposalVote for tag 5 and the subledger pool for tag 6. -/
set_option autoImplicit false
namespace DecisionGov.GenesisVote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslGenericEntry

accounts Roles := config, witness
open Roles

private abbrev bad := Err.invalidAccountData
private abbrev configSpec : AccountSpec (Fin count) :=
  { owner := .program, minSize := 264, magic := some (0, 0x3147464e4f435647) } -- GVCONFG1

/-- Current Config::deserialize accepts trailing bytes. Both terminal flags
    are booleans and cannot be set together. -/
@[inline, dsl_unroll] def readConfig : Query (Fin count) 1 Unit := do
  Query.check ((← ixLen) == 1) Err.invalidInstructionData
  let sealed ← byte config 257
  let refunds ← byte config 258
  Query.check (sealed <= 1 && refunds <= 1 && (sealed == 0 || refunds == 0)) bad

/-- The original checks execution on this proposal, independently of the
    distribution_executed flag on the configuration. -/
@[inline] def assertExecuted (_ : UInt64) : Handler 0 (Fin count) 1 Unit Unit where
  targets := Fin.elim0
  specs := [(config, configSpec),
    (witness, { owner := .program, minSize := 112, magic := some (0, 0x3156504f52505647) })] -- GVPROPV1
  read := do
    readConfig
    Query.check (← same (.field witness 8) (.account config)) bad
    Query.check ((← byte witness 96) == 1) bad
  compute := fun _ _ => Pure.pure ()
  fields := Fin.elim0
  event := fun _ slot _ => ⟨5, slot, 0, 0, 0⟩

/-- Slot equality is sufficient. Pool balances and market resolution are
    the responsibility of the downstream subledger instruction. -/
@[inline] def assertBootstrapEnded (_ : UInt64) : Handler 0 (Fin count) 1 UInt64 Unit where
  targets := Fin.elim0
  specs := [(config, configSpec)]
  read := do
    readConfig
    Query.check (← same (.field config 136) (.account witness)) bad
    Query.check (← same (.field config 104) (.owner witness)) bad
    word config 233
  compute := fun deadline slot => Scalar.require (deadline <= slot) Err.invalidInstructionData
  fields := Fin.elim0
  event := fun deadline slot _ => ⟨6, slot, deadline, 0, 0⟩

open LeanSVM.AccountView DecisionGov.Adapter in
/-- Rust uses a nine-byte seed and five descriptors for the config, then
    an eleven-byte seed and three descriptors for an executed proposal.
    Scratch space holds descriptors [0,80), address [80,112), bump 112 and
    the seed at 120. Validate bounds before reading any seed bytes. -/
@[noinline] def authenticate (input : Ptr) : SolanaM Unit := do
  let (cfg, second, ix, program) ← Input.parse2 input
  AccountView.requireNonDup cfg
  AccountView.requireNonDup second
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  check ((← AccountView.dataLen cfg) >= 264)
  let work ← stackAlloc 136
  let d := AccountView.dataPtr cfg
  storeU64 work 120 0x69666e6f635f7667
  storeU8 work 128 0x67 -- gv_config
  seed work 0 (work+120) 9
  seed work 16 (d+8) 32
  seed work 32 (d+136) 32
  seed work 48 (d+241) 8
  seed work 64 (d+249) 8
  requirePda work 5 program (keyPtr cfg)
  check ((← loadU8 work 112) == (← loadU8 d 232))
  if (← loadU8 ix.ptr 0) == 5 then
    check ((← AccountView.dataLen second) >= 112)
    storeU64 work 120 0x6f706f72705f7667
    storeU32 work 128 0x6c6173 -- gv_proposal
    seed work 0 (work+120) 11
    seed work 16 (keyPtr cfg) 32
    seed work 32 (AccountView.dataPtr second+40) 32
    requirePda work 3 program (keyPtr second)

def handleExecuted (input : Ptr) : SolanaM Unit :=
  dsl_entry assertExecuted getClockSlot bad input

def handleEnded (input : Ptr) : SolanaM Unit :=
  dsl_entry assertBootstrapEnded getClockSlot bad input

def rows : CheckedDispatch.OpcodeRows := [(5, handleExecuted), (6, handleEnded)]

def dispatch (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly count (fun i => do
    authenticate i
    unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData i)) Err.invalidArgument input

end DecisionGov.GenesisVote
