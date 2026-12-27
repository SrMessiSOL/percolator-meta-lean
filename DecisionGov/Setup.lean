import Init

/-!
Pure host-side instruction planner from percolator-meta d1a147c, setup/src/lib.rs.
It emits classic SPL Token and System Program instruction data and account
metas. The caller must sign and submit all six together. No transaction is
executed here. Quantities that panic in Rust return none in Lean.

The TWAP namespace models two checks specific to twap-program/src/lib.rs.
The original TWAP setup requires a special 1-of-1 Squads wrapper. These rules
are independent of the separate decision-market receipt consumer.
-/
set_option autoImplicit false
namespace DecisionGov.Setup

def defaultCoinSupplyCoins : UInt64 := 42_000_000
def defaultCoinDecimals : UInt8 := 6

/-- Rust checks the power before the product, even for zero coins. -/
def rawSupply (coins : UInt64) (decimals : UInt8) : Option UInt64 :=
  let scale : Nat := 10 ^ decimals.toNat
  let total := coins.toNat * scale
  if scale < 2^64 ∧ total < 2^64 then some (UInt64.ofNat total) else none

theorem raw_supply_exact {coins amount : UInt64} {decimals : UInt8}
    (planned : rawSupply coins decimals = some amount) :
    10 ^ decimals.toNat < (2:Nat)^64 ∧ amount.toNat = coins.toNat * 10 ^ decimals.toNat := by
  unfold rawSupply at planned
  dsimp only at planned
  split at planned
  next valid =>
    cases Option.some.inj planned
    refine ⟨valid.1, ?_⟩
    exact Nat.mod_eq_of_lt valid.2
  next => contradiction

def defaultRawSupply := rawSupply defaultCoinSupplyCoins defaultCoinDecimals

theorem default_raw_units : defaultRawSupply = some 42_000_000_000_000 := by decide

def systemProgram : ByteArray := ⟨Array.replicate 32 0⟩
def tokenProgram : ByteArray :=
  ⟨#[6,221,246,225,215,101,161,147,217,203,225,70,206,235,121,172,
     28,180,133,237,95,91,55,145,58,140,245,133,126,255,0,169]⟩
def rentSysvar : ByteArray :=
  ⟨#[6,167,213,23,25,44,92,81,33,140,201,76,61,74,241,127,
     88,218,238,8,155,161,253,68,227,219,217,138,0,0,0,0]⟩

structure AccountMeta where
  key : ByteArray
  signer : Bool := false
  writable : Bool := false
  deriving BEq

structure Instruction where
  program : ByteArray
  accounts : Array AccountMeta
  data : ByteArray
  deriving BEq

private def le64 (n : UInt64) : ByteArray := Id.run do
  let mut data := ByteArray.empty
  for i in [0:8] do
    data := data.push ((n >>> UInt64.ofNat (8*i)).toUInt8)
  return data

/-- Rent::default() of the pinned Solana SDK 1.18, for the fixed 82- and
165-byte SPL records. These are the original planner's rent assumptions. -/
private def createTokenRecord (payer address : ByteArray) (size : UInt64) : Instruction :=
  let rent := (128 + size) * 3480 * 2
  let data : ByteArray := ⟨#[0,0,0,0]⟩
  ⟨systemProgram, #[⟨payer, true, true⟩, ⟨address, true, true⟩],
    data ++ le64 rent ++ le64 size ++ tokenProgram⟩

/-- Create and initialize a mint without freeze authority and a new token
account. Mint directly to that account and revoke MintTokens authority.
Signers are payer, mint, destination and the transient mint authority. -/
def initFixedSupplyCoinIxs (payer mint mintAuthority destination destinationOwner : ByteArray)
    (decimals : UInt8) (coins : UInt64) : Option (Array Instruction) := do
  guard ([payer, mint, mintAuthority, destination, destinationOwner].all (·.size == 32))
  let amount ← rawSupply coins decimals
  let mintW : AccountMeta := { key := mint, writable := true }
  let destW : AccountMeta := { key := destination, writable := true }
  let auth : AccountMeta := { key := mintAuthority, signer := true }
  let rent : AccountMeta := { key := rentSysvar }
  let initMint : ByteArray := ⟨#[0, decimals]⟩
  let mintTo : ByteArray := ⟨#[7]⟩
  return #[
    createTokenRecord payer mint 82,
    ⟨tokenProgram, #[mintW, rent], (initMint ++ mintAuthority).push 0⟩,
    createTokenRecord payer destination 165,
    ⟨tokenProgram, #[destW, { key := mint }, { key := destinationOwner }, rent], ⟨#[1]⟩⟩,
    ⟨tokenProgram, #[mintW, destW, auth], mintTo ++ le64 amount⟩,
    ⟨tokenProgram, #[mintW, auth], ⟨#[6,0,0]⟩⟩]

def defaultInitCoinIxs (payer mint mintAuthority destination destinationOwner : ByteArray) :=
  initFixedSupplyCoinIxs payer mint mintAuthority destination destinationOwner
    defaultCoinDecimals defaultCoinSupplyCoins

namespace TWAP

def squadsProgram : ByteArray :=
  ⟨#[6,129,196,206,71,226,35,104,184,177,85,94,200,135,175,9,
     46,252,126,251,182,108,163,245,47,191,104,212,172,156,183,168]⟩
def multisigDisc : ByteArray := ⟨#[224,116,121,186,68,161,79,236]⟩
def minTimelockSecs : UInt32 := 7 * 24 * 60 * 60

/-- Direct translation of validate_metadao_squads_control. The optional rent
collector shifts the bump and member vector by 32 bytes. The Rust reader
permits extra account allocation after the single member. -/
def validateMetadaoSquadsControl (data metadao : ByteArray) : Bool :=
  let member := match (data[94]? : Option UInt8) with
    | some 0 => 100
    | some 1 => 132
    | _ => 0
  metadao.size == 32 && member != 0 && data.size >= member + 33 &&
    data.extract 0 8 == multisigDisc &&
    (data.extract 72 74).data == #[1,0] &&
    (data.extract (member-4) member).data == #[1,0,0,0] &&
    data.extract member (member+32) == metadao && data[member+32]? == some 7

/-- Decode the timelock. The gate separately requires all four bytes. -/
def readTimeLock (data : ByteArray) : UInt32 := Id.run do
  let mut value : UInt32 := 0
  for i in [0:4] do
    value := value ||| ((data[74+i]?.getD 0).toUInt32 <<< UInt32.ofNat (8*i))
  return value

/-- Only the Squads binding and nonzero program/DAO keys from process_init_config.
Account ownership is a caller-supplied fact. This does not validate the rest
of the TWAP accounts, payer, PDA seeds or configuration. -/
def initAuthorityGate (owner data metadao percolator : ByteArray) : Bool :=
  owner == squadsProgram && metadao != systemProgram &&
    percolator.size == 32 && percolator != systemProgram &&
    data.size >= 78 && data.extract 40 72 == metadao &&
    readTimeLock data >= minTimelockSecs && validateMetadaoSquadsControl data metadao

theorem init_requires_membership (owner data metadao percolator : ByteArray)
    (accepted : initAuthorityGate owner data metadao percolator = true) :
    validateMetadaoSquadsControl data metadao = true :=
  (Bool.and_eq_true _ _ |>.mp accepted).2

theorem init_requires_week (owner data metadao percolator : ByteArray)
    (accepted : initAuthorityGate owner data metadao percolator = true) :
    minTimelockSecs ≤ readTimeLock data := by
  simp only [initAuthorityGate, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.1.2

end TWAP
end DecisionGov.Setup
