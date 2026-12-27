import Init

/-!
Pure proxy-admin policy from percolator-meta d1a147c, market-controller/src/lib.rs.
The bytes are the original v16 Percolator instruction after removing the outer
proxy tag 0. These tags belong to that ABI, not percolator-lean's Core dispatch.

The caller supplies authenticated account facts, PDA derivations and reads from
the same market snapshot. A successful result describes the account metas to
request in a CPI. It neither signs nor invokes a program. Runtime privileges
and the engine's own instruction validation still apply. Dedicated custody
transitions, shutdown, returns and terminal cleanup are separate entrypoints.
-/
set_option autoImplicit false
namespace DecisionGov.Controller

structure Account where
  key : ByteArray
  signer : Bool := false
  writable : Bool := false
  deriving BEq

/-- Only the accounting reader's InvalidAsset case may become generation zero. -/
inductive Generation where
  | configured (marketId : UInt64)
  | invalidAsset
  | readError

structure Context where
  governance : Account
  controller : Account
  market : Account
  program : ByteArray
  marketOwner : ByteArray
  executable : Bool
  /-- Bound to the controller program and the market-controller seed. -/
  controllerAddress : ByteArray → ByteArray → ByteArray → ByteArray
  /-- Bound to the controller program and the asset-generation seed. -/
  witnessAddress : ByteArray → UInt16 → UInt64 → ByteArray
  tradeFeeBps : Option UInt64
  resolvePolicy : Option (UInt64 × UInt64)
  generation : UInt16 → Generation
  insuranceRoles : UInt16 → Option (ByteArray × ByteArray)

def adminTagAllowed (tag : UInt8) : Bool :=
  [19, 34, 35, 37, 38, 40, 49, 51, 55, 58, 62, 69].contains tag

/-- The binding checked by controller_bump. Derivation itself is external. -/
def controllerBound (c : Context) : Bool :=
  c.executable && c.marketOwner == c.program &&
  [c.governance.key, c.market.key, c.controller.key, c.program].all (·.size == 32) &&
  c.controller.key == c.controllerAddress c.governance.key c.market.key c.program

-- The callers check the exact wire length before accepting decoded fields.
private def byte (d : ByteArray) (i : Nat) : UInt8 := d[i]?.getD 0

private def le16 (d : ByteArray) (i : Nat) : UInt16 :=
  (byte d i).toUInt16 ||| ((byte d (i+1)).toUInt16 <<< 8)

/-- Little-endian field read, zero padded. Acceptance requires the exact wire length. -/
def le64 (d : ByteArray) (i : Nat) : UInt64 := Id.run do
  let mut n : UInt64 := 0
  for j in [0:8] do
    n := n ||| ((byte d (i+j)).toUInt64 <<< UInt64.ofNat (8*j))
  return n

/-- A zero backing-fee reset is permitted. Activation keeps both insurance
roles on the controller. The generation parser checks all lifecycle lengths. -/
def validateAdminInstructionData (d controller : ByteArray) : Bool :=
  match (d[0]? : Option UInt8) with
  | some 51 => d.size == 7 && le16 d 3 == 0 && le16 d 5 == 0
  | some 40 =>
    match (d[1]? : Option UInt8) with
    | some 1 => false
    | some 0 => d.size == 148 && d.extract 20 52 == controller && d.extract 52 84 == controller
    | _ => true
  | _ => true

def validateTradeFeeUpdate (d : ByteArray) (current : UInt64) : Bool :=
  if d[0]? == some 55 then d.size == 9 && decide (le64 d 1 ≤ current) else true

def deadlineAllowed (current requested : UInt64) : Bool :=
  current == 0 || decide (requested ≤ current)

def validatePermissionlessResolveUpdate (d : ByteArray) (stale delay : UInt64) : Bool :=
  if d[0]? == some 38 then
    d.size == 17 && deadlineAllowed stale (le64 d 1) && deadlineAllowed delay (le64 d 9)
  else true

/-- The outer option models parser failure. The inner option is absent for other tags. -/
def restartAssetIndex (d : ByteArray) : Option (Option UInt16) :=
  if d[0]? == some 69 then
    if d.size == 19 then some (some (le16 d 1)) else none
  else some none

structure Target where
  index : UInt16
  nativeTailLen : Nat
  permitsUnconfigured : Bool
  deriving BEq

/-- Some none denotes an instruction that is independent of asset generation. -/
def generationBoundAsset (d : ByteArray) : Option (Option Target) := do
  let parse := fun (len offset : Nat) (tail : Nat) (activation : Bool) => do
    guard (d.size == len)
    return some (Target.mk (le16 d offset) tail activation)
  match (d[0]? : Option UInt8) with
  | some 34 => parse 156 1 (byte d 19).toNat false
  | some 35 => parse 35 1 0 false
  | some 40 => parse 148 2 0 (d[1]? == some 0)
  | some 51 =>
    guard (d.size == 7)
    return some ⟨le16 d 1 / 2, 0, false⟩
  | some 62 | some 69 => parse 19 1 0 false
  | _ => return none

/-- Only asset zero, generation one, may omit the read-only witness. When
present, it must be the last account and is removed before forwarding. -/
def checkGeneration (c : Context) (target : Target) (tail : Array Account) :
    Option (Array Account) := do
  let id ← match c.generation target.index with
    | .configured id => some id
    | .invalidAsset => if target.permitsUnconfigured then some 0 else none
    | .readError => none
  if target.index == 0 && id == 1 && tail.size == target.nativeTailLen then
    return tail
  guard (tail.size == target.nativeTailLen + 1)
  let witness ← tail[target.nativeTailLen]?
  guard (!witness.signer && !witness.writable &&
    witness.key == c.witnessAddress c.market.key target.index id)
  return tail.pop

private def checkedMetas (c : Context) (tag : UInt8) (d : ByteArray) (tail : Array Account) :
    Option (Array Account) := do
  guard (validateAdminInstructionData d c.controller.key && controllerBound c)
  guard (tail.all (·.key.size == 32))
  if tag == 55 then
    let current ← c.tradeFeeBps
    guard (validateTradeFeeUpdate d current)
  if tag == 38 then
    let (stale, delay) ← c.resolvePolicy
    guard (validatePermissionlessResolveUpdate d stale delay)
  let target ← generationBoundAsset d
  let native ← match target with
    | none => some tail
    | some t => checkGeneration c t tail
  if let some index ← restartAssetIndex d then
    let (authority, operator) ← c.insuranceRoles index
    guard (authority == c.controller.key && operator == c.controller.key)
  return #[{ c.controller with signer := true }, { c.market with signer := false, writable := true }] ++ native

/-- Policy part of process_proxy_admin. An absent result means refusal. -/
def processProxyAdmin (c : Context) (d : ByteArray) (tail : Array Account := #[]) :
    Option (Array Account) :=
  match d[0]? with
  | none => none
  | some tag =>
    if adminTagAllowed tag && c.governance.signer then checkedMetas c tag d tail else none

theorem unlisted_rejected (c : Context) (d : ByteArray) (tail : Array Account) (tag : UInt8)
    (first : d[0]? = some tag) (denied : adminTagAllowed tag = false) :
    processProxyAdmin c d tail = none := by
  simp [processProxyAdmin, first, denied]

theorem unsigned_rejected (c : Context) (d : ByteArray) (tail : Array Account)
    (unsigned : c.governance.signer = false) : processProxyAdmin c d tail = none := by
  unfold processProxyAdmin
  split <;> simp [unsigned]

theorem published_deadline_bound {current requested : UInt64} (published : current ≠ 0)
    (accepted : deadlineAllowed current requested = true) : requested ≤ current := by
  simpa [deadlineAllowed, published] using accepted

theorem trade_fee_capped (d : ByteArray) (current : UInt64) (tag : d[0]? = some 55)
    (accepted : validateTradeFeeUpdate d current = true) :
    d.size = 9 ∧ le64 d 1 ≤ current := by
  simpa [validateTradeFeeUpdate, tag, Bool.and_eq_true] using accepted

theorem activation_binds_insurance (d controller : ByteArray)
    (tag : d[0]? = some 40) (action : d[1]? = some 0)
    (accepted : validateAdminInstructionData d controller = true) :
    d.size = 148 ∧ d.extract 20 52 = controller ∧ d.extract 52 84 = controller := by
  simpa [validateAdminInstructionData, tag, action, Bool.and_eq_true, and_assoc] using accepted

end DecisionGov.Controller
