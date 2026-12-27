import DecisionGov.MetaWire

/-!
Original distribution/src/lib.rs at aeyakovenko/percolator-meta
d1a147cc36d3302fc2115d77a8adae7b4fa87241. The six transitions take complete
tagged instruction bytes. This distributor imposes no election or LP policy.

Address derivation, account ownership, writable privileges, rent, the clock
and the SPL program are authenticated by the caller. A signer key is supplied
only after signature verification. Each state owns its proposal accounts.
Failed operations return none without changing the previous state.
-/
set_option autoImplicit false
namespace DecisionGov.LegacyDistribution
open MetaWire

structure Mint where
  key : Nat
  supply : Nat
  mintRevoked : Bool
  freezeRevoked : Bool
  spl : Bool := true
  deriving Repr, BEq

structure TokenAccount where
  key : Nat
  owner : Nat
  mint : Nat
  amount : Nat
  initialized : Bool := true
  spl : Bool := true
  deriving Repr, BEq

structure Proposal where
  key : Nat
  id : Nat
  creator : Nat
  capacity : Nat
  count : Nat := 0
  total : Nat := 0
  won : Bool := false
  entries : ByteArray := ByteArray.empty
  deriving BEq

structure State where
  key : Nat
  mint : Mint
  vault : TokenAccount
  authority : Nat
  window : Nat
  supply : Nat
  bump : Nat
  winner : Nat := 0
  sealSlot : Nat := 0
  proposals : List Proposal := []
  deriving BEq

def configBytes (s : State) : Option ByteArray :=
  serialize .distribution [s.mint.key, s.vault.key, s.authority, s.window, s.supply,
    s.winner, s.sealSlot, s.bump]

def proposal (s : State) (key : Nat) : Option Proposal :=
  s.proposals.find? fun p => p.key == key

/-- Creation funds rent for this size but allocates only the header. -/
def fundedSize (p : Proposal) : Nat := entryOffset p.capacity.toUInt32

def proposalBytes (s : State) (key : Nat) : Option ByteArray := do
  let p ← proposal s key
  guard (p.entries.size = p.count * 40)
  let head ← serialize .header [s.key, p.id, p.creator, p.capacity, p.count, p.total,
    if p.won then 1 else 0]
  return head ++ p.entries

def entry (p : Proposal) (i : Nat) : Option (Nat × Nat) := do
  guard (i < p.count)
  return (← word p.entries (40*i) 32, ← word p.entries (40*i+32) 8)

private def replace (s : State) (p : Proposal) : State :=
  { s with proposals := s.proposals.map (fun q => if q.key == p.key then p else q) }

def validateRecipientTokenDestination (dest : TokenAccount) (owner mint : Nat) : Bool :=
  dest.spl && dest.initialized && dest.owner == owner && dest.mint == mint

def initConfig (key authority bump : Nat) (payerSigned : Bool) (mint : Mint)
    (vault : TokenAccount) (ix : ByteArray) : Option State := do
  guard (payerSigned && ix.size == 17 && ix[0]? == some 0)
  let window ← word ix 1 8
  let supply ← word ix 9 8
  guard (0 < supply ∧ 0 < window ∧ mint.supply = supply ∧ supply ≤ vault.amount ∧
    vault.amount < 2^64)
  guard (mint.spl && mint.mintRevoked && mint.freezeRevoked &&
    validateRecipientTokenDestination vault key mint.key)
  let s : State := { key, mint, vault, authority, window, supply, bump }
  guard (key < 2^256 && (configBytes s).isSome)
  return s

def createProposal (s : State) (key : Nat) (creatorSigner : Option Nat) (ix : ByteArray) :
    Option State := do
  let creator ← creatorSigner
  guard (s.winner == 0 && ix.size == 13 && ix[0]? == some 1)
  let id ← word ix 1 8
  let capacity ← word ix 9 4
  guard (0 < capacity ∧ capacity ≤ 10000 ∧ 0 < key ∧ key < 2^256 ∧ creator < 2^256)
  guard (!s.proposals.any fun p => p.key == key || p.id == id)
  return { s with proposals := { key, id, creator, capacity } :: s.proposals }

/-- The instruction contains a u32 count followed by exactly that many
    32-byte keys and u64 amounts. Duplicate keys and zero-length batches are
    legal. The runtime permits at most 10,240 additional bytes per reallocation.
    The outer transaction size limit is separate from this instruction model. -/
def appendEntries (s : State) (key : Nat) (creatorSigner : Option Nat) (ix : ByteArray) :
    Option State := do
  let p ← proposal s key
  guard (creatorSigner == some p.creator && !p.won && s.winner == 0 && ix[0]? == some 2)
  let count ← word ix 1 4
  guard (ix.size = 5 + count * 40 ∧ p.count + count ≤ p.capacity ∧ count * 40 ≤ 10240)
  let mut total := p.total
  for i in [0:count] do
    let recipient ← word ix (5 + i*40) 32
    let amount ← word ix (37 + i*40) 8
    guard (recipient ≠ 0 ∧ amount ≠ 0 ∧ total + amount < 2^64 ∧ total + amount ≤ s.supply)
    total := total + amount
  return replace s { p with count := p.count + count, total,
                            entries := p.entries ++ ix.extract 5 ix.size }

/-- A nonempty proposal can win below its declared capacity or the full supply. -/
def sealWinner (s : State) (key now : Nat) (authoritySigner : Option Nat) (ix : ByteArray) :
    Option State := do
  let p ← proposal s key
  guard (ix == le 3 1 && authoritySigner == some s.authority)
  guard (s.winner = 0 ∧ p.count > 0 ∧ p.total ≤ s.supply ∧ now < 2^64)
  return replace { s with winner := key, sealSlot := now } { p with won := true }

def deadline (s : State) : Nat := min (s.sealSlot + s.window) (2^64 - 1)

/-- Exactly one indexed amount is zeroed after transfer. Neither the key
    nor the proposal's original total changes. No ATA derivation is required. -/
def claim (s : State) (key vault now : Nat) (recipientSigner : Option Nat)
    (dest : TokenAccount) (ix : ByteArray) : Option (State × TokenAccount) := do
  guard (ix.size == 5 && ix[0]? == some 4 && s.winner != 0 && s.winner == key)
  guard (vault = s.vault.key ∧ now < deadline s)
  let p ← proposal s key
  let i ← word ix 1 4
  let (recipient, amount) ← entry p i
  guard (recipientSigner == some recipient && validateRecipientTokenDestination dest recipient s.mint.key)
  guard (amount > 0 ∧ amount ≤ s.vault.amount ∧ dest.amount + amount < 2^64)
  let off := i * 40 + 32
  let entries := p.entries.extract 0 off ++ le 0 8 ++ p.entries.extract (off+8) p.entries.size
  let next := replace s { p with entries }
  return ({ next with vault := { s.vault with amount := s.vault.amount - amount } },
          { dest with amount := dest.amount + amount })

/-- The entire observed vault balance burns at or after the exclusive claim
    deadline. The Rust instruction leaves the config and winning entries alone.
    Calling again with a zero vault is a successful no-op. -/
def burnUnclaimed (s : State) (vault mint now : Nat) (crankerSigned : Bool)
    (ix : ByteArray) : Option State := do
  guard (ix == le 5 1 && crankerSigned && s.winner != 0)
  guard (vault = s.vault.key ∧ mint = s.mint.key ∧ deadline s ≤ now ∧ now < 2^64 ∧
    s.vault.amount ≤ s.mint.supply)
  return { s with mint := { s.mint with supply := s.mint.supply - s.vault.amount },
                  vault := { s.vault with amount := 0 } }

/-- Canonical address and bump for a seed list, supplied for this program
    by the caller. A missing fact never authorizes a signature. -/
abbrev FindPda := List ByteArray → Option (Nat × Nat)

inductive ConfigSeedVersion where
  | authority | claimWindow
  deriving BEq, Repr

private def configSeeds (s : State) (version : ConfigSeedVersion) : List ByteArray :=
  let mint := le s.mint.key 32
  let authority := le s.authority 32
  match version with
  | .claimWindow => distributionSeeds mint authority s.window.toUInt64
  | .authority => ["dist_config".toUTF8, mint, authority]

def configSeedVersion (find : FindPda) (s : State) : Option ConfigSeedVersion := do
  guard (s.bump < 256 ∧ s.key < 2^256 ∧ s.mint.key < 2^256 ∧
    s.authority < 2^256 ∧ s.window < 2^64)
  let expected := some (s.key, s.bump)
  if find (configSeeds s .claimWindow) == expected then return .claimWindow
  if find (configSeeds s .authority) == expected then return .authority
  none

/-- Return the checked signer seeds for the SPL CPI, including its bump. -/
def invokeConfigSigned (find : FindPda) (s : State) : Option (List ByteArray) := do
  let version ← configSeedVersion find s
  return configSeeds s version ++ [le s.bump 1]

inductive SystemOp where
  | transfer (lamports : Nat)
  | allocate (size : Nat)
  | assign (program : Nat)
  deriving BEq, Repr

/-- Plan system calls for a canonical, data-empty, system-owned PDA.
    Only the missing rent is transferred. Allocate and assign use PDA signing.
    The proposal caller separately prefunds rent for fundedSize before
    requesting allocation of the 104-byte header. -/
def createPdaRobust (program size current rentMinimum : Nat) (systemOwned dataEmpty : Bool) :
    Option (List SystemOp) := do
  guard (systemOwned && dataEmpty)
  guard (program < 2^256 ∧ size < 2^64 ∧ current < 2^64 ∧ rentMinimum < 2^64)
  let funding := if current < rentMinimum then [SystemOp.transfer (rentMinimum - current)] else []
  return funding ++ [.allocate size, .assign program]

/-- Account arguments left after the external privilege and ownership checks.
    Tags 1, 2 and 3 all use a proposal key and one authenticated signer. -/
inductive Accounts where
  | init (key authority bump : Nat) (payerSigned : Bool) (mint : Mint) (vault : TokenAccount)
  | proposal (key : Nat) (signer : Option Nat)
  | claim (key vault : Nat) (signer : Option Nat) (dest : TokenAccount)
  | burn (vault mint : Nat) (signed : Bool)

/-- Dispatch the tagged bytes against a single config. Only a claim returns
    an updated recipient account. The zero-balance burn issues no signed CPI. -/
def processInstruction (find : FindPda) (state : Option State) (accounts : Accounts)
    (now : Nat) (ix : ByteArray) : Option (State × Option TokenAccount) := do
  let tag ← ix[0]?
  match tag, state, accounts with
  | 0, none, .init key authority bump signed mint vault =>
    let s ← initConfig key authority bump signed mint vault ix
    guard (configSeedVersion find s == some .claimWindow)
    return (s, none)
  | 1, some s, .proposal key signer =>
    let next ← createProposal s key signer ix
    let id ← word ix 1 8
    let (expected, bump) ← find (distributionProposalSeeds (le s.key 32) id.toUInt64)
    guard (key = expected ∧ bump < 256)
    return (next, none)
  | 2, some s, .proposal key signer =>
    return (← appendEntries s key signer ix, none)
  | 3, some s, .proposal key signer =>
    return (← sealWinner s key now signer ix, none)
  | 4, some s, .claim key vault signer dest =>
    let (next, paid) ← claim s key vault now signer dest ix
    let _ ← invokeConfigSigned find s
    return (next, some paid)
  | 5, some s, .burn vault mint signed =>
    let next ← burnUnclaimed s vault mint now signed ix
    if s.vault.amount != 0 then guard (invokeConfigSigned find s).isSome
    return (next, none)
  | _, _, _ => none

end DecisionGov.LegacyDistribution
