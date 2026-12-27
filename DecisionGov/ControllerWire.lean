import DecisionGov.Controller
import DecisionGov.AccountWire
import DecisionGov.V16

/-!
Pure plans for market-controller/src/lib.rs at d1a147c, using the declared
controller program ID. AccountWire checks the supplied slab bytes. External
inputs are the pinned engine layout, Solana PDA syscalls, clock, rent and
observed post-CPI balances. A plan describes the successful path only.
The runtime must still enforce privileges, aliasing, callee checks and
atomic execution. No account mutation or signature takes place here.
-/
set_option autoImplicit false
namespace DecisionGov.ControllerWire
open V16 AccountWire

-- 3ueoyr1JepT2DvPxh8LrhdJZ6YsL2sT9Sm7y3TfNyfi9
def controllerProgram : Pubkey :=
  ⟨#[43, 52, 83, 236, 163, 66, 98, 2, 61, 76, 246, 216, 8, 129, 67, 202, 76, 0, 4, 54, 66, 230, 99, 19, 242, 205, 44, 231, 28, 236, 0, 250], by decide⟩
-- ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL
def ataProgram : Pubkey :=
  ⟨#[140, 151, 37, 143, 78, 36, 137, 241, 187, 61, 16, 41, 20, 142, 13, 131, 11, 90, 19, 153, 218, 255, 16, 132, 4, 142, 123, 216, 219, 233, 248, 89], by decide⟩
-- Sub1edger1111111111111111111111111111111111
def subledgerProgram : Pubkey :=
  ⟨#[6, 162, 250, 216, 4, 97, 147, 69, 84, 211, 185, 213, 35, 28, 57, 16, 235, 66, 90, 243, 209, 183, 16, 170, 237, 30, 46, 220, 0, 0, 0, 0], by decide⟩
-- TwapBuyBurn11111111111111111111111111111111
def twapProgram : Pubkey :=
  ⟨#[6, 230, 209, 119, 12, 147, 112, 133, 159, 99, 50, 61, 88, 123, 184, 35, 28, 178, 107, 15, 216, 46, 187, 3, 61, 183, 62, 167, 0, 0, 0, 0], by decide⟩
-- Res1dua1Distr1butor111111111111111111111111
def residualProgram : Pubkey :=
  ⟨#[6, 80, 192, 26, 214, 246, 70, 253, 32, 12, 17, 24, 32, 20, 203, 255, 148, 15, 142, 83, 17, 231, 223, 230, 50, 119, 232, 137, 169, 0, 0, 0], by decide⟩
-- SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf
def squadsProgram : Pubkey :=
  ⟨#[6, 129, 196, 206, 71, 226, 35, 104, 184, 177, 85, 94, 200, 135, 175, 9, 46, 252, 126, 251, 182, 108, 163, 245, 47, 191, 104, 212, 172, 156, 183, 168], by decide⟩
-- TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA
def tokenProgram : Pubkey :=
  ⟨#[6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169], by decide⟩
def systemProgram : Pubkey := Vector.replicate 32 0
def raw (key : Pubkey) : ByteArray := ByteArray.mk key.toArray
def keyOfNat (n : Nat) : Pubkey := Vector.ofFn fun i => (n >>> (8 * i.val)).toUInt8
private def one (n : UInt8) := ByteArray.mk #[n]
private def u16 := pushU16 ByteArray.empty
private def u64 := pushU64 ByteArray.empty

structure Info where
  key : Pubkey
  owner : Pubkey := systemProgram
  data : ByteArray := ByteArray.empty
  signer : Bool := false
  writable : Bool := false
  executable : Bool := false
  lamports : UInt64 := 0

abbrev Seeds := List ByteArray
structure Pda where
  find : Seeds → Pubkey → Pubkey × UInt8
  create : Seeds → Pubkey → Option Pubkey

structure Env where
  pda : Pda
  slots : Slots
  insurance : InsuranceOffsets
  backing : Accounting.Domains BackingOffsets
  sides : Accounting.Domains SideOffsets
  mode : Nat
  capital : Nat
  portfolios : Nat
  currentSlot : Nat
  clock : UInt64
  marketId : Nat
  portfolioId : Nat
  rent : UInt64 → UInt64
  /-- Actual transit balance immediately after each withdrawal series or slab close. -/
  transitAfter : Pubkey → Option UInt64
  /-- Controller lamports after marker funding and both token closures. -/
  recovered : Option UInt64

inductive Step where
  | cpi (ix : Instruction) (signers : List Seeds)
  | writeMarker (target : Pubkey) (data : ByteArray)
  deriving BEq
abbrev Plan := List Step

private def ro (k : Pubkey) : AccountMeta := ⟨k, false, false⟩
private def wr (k : Pubkey) : AccountMeta := ⟨k, false, true⟩
private def sig (k : Pubkey) : AccountMeta := ⟨k, true, false⟩
private def sw (k : Pubkey) : AccountMeta := ⟨k, true, true⟩
private def call (p : Pubkey) (a : List AccountMeta) (d : ByteArray) (s : List Seeds) : Step :=
  .cpi ⟨p, a, d⟩ s

private def controllerSeeds (g m p : Pubkey) : Seeds :=
  ["market-controller".toUTF8, raw g, raw m, raw p]

def controllerAddress (pd : Pda) (g m p : Pubkey) :=
  pd.find (controllerSeeds g m p) controllerProgram

def assetGenerationWitnessAddress (pd : Pda) (m : Pubkey) (i : UInt16) (id : UInt64) :=
  pd.find ["asset-generation".toUTF8, raw m, u16 i, u64 id] controllerProgram

private def operatorSeeds (c : Pubkey) (i : UInt16) : Seeds :=
  ["shutdown-insurance".toUTF8, raw c, u16 i]

def shutdownInsuranceOperatorAddress (pd : Pda) (c : Pubkey) (i : UInt16) :=
  pd.find (operatorSeeds c i) controllerProgram

private def retiredSeeds (p m : Pubkey) : Seeds := ["retired-market".toUTF8, raw p, raw m]
def retiredMarketAddress (pd : Pda) (p m : Pubkey) :=
  pd.find (retiredSeeds p m) controllerProgram

def markerBytes (p m : Pubkey) := "MKTRET01".toUTF8 ++ raw p ++ raw m

def retiredMarketMarkerState (pd : Pda) (a : Info) (p m : Pubkey) : Option (Bool × UInt8) := do
  let (expected, bump) := retiredMarketAddress pd p m
  guard (a.key == expected)
  if a.owner == systemProgram && a.data.size == 0 then return (false, bump)
  guard (a.owner == controllerProgram && a.data == markerBytes p m)
  return (true, bump)

private def pay (fromKey toKey : Pubkey) (amount : UInt64) (s : Seeds) : Plan :=
  if amount == 0 then [] else
    [call systemProgram [sw fromKey, wr toKey] (ByteArray.mk #[2,0,0,0] ++ u64 amount) [s]]

def createPda (payer target system : Info) (seeds payerSeeds : Seeds) (size rent : UInt64) :
    Option Plan := do
  guard (payer.writable && target.writable && system.key == systemProgram &&
    target.owner == system.key && target.data.size == 0)
  let deficit := if target.lamports < rent then rent - target.lamports else 0
  return pay payer.key target.key deficit payerSeeds ++
    [call systemProgram [sw target.key] (ByteArray.mk #[8,0,0,0] ++ u64 size) [seeds],
     call systemProgram [sw target.key] (ByteArray.mk #[1,0,0,0] ++ raw controllerProgram) [seeds]]

def controllerBump (pd : Pda) (g c m p : Info) : Option UInt8 := do
  guard (p.executable && m.owner == p.key)
  let (expected, bump) := controllerAddress pd g.key m.key p.key
  guard (c.key == expected)
  return bump

def signerSeeds (g m p : Pubkey) (bump : UInt8) : Seeds :=
  controllerSeeds g m p ++ [one bump]

private def bindController (e : Env) (g c m p : Info) : Option Seeds := do
  return signerSeeds g.key m.key p.key (← controllerBump e.pda g c m p)

def validateTwapCustodyAdmin (pd : Pda) (g m p : Pubkey) (cfg : Info)
    (admin authority operator : Pubkey) : Bool :=
  let d := cfg.data
  let ms := d.extract 104 136
  let pool := d.extract 225 257
  cfg.owner == twapProgram && d.size >= 272 && d.extract 0 8 == "TWAPCFG1".toUTF8 &&
    d.extract 40 72 == raw m && d.extract 72 104 == raw p && d[170]? == some 0 &&
    (pd.find ["multisig".toUTF8, ms, "vault".toUTF8, one 0] squadsProgram).1 == g &&
    pd.create ["twap_config".toUTF8, raw m, ms, d.extract 8 40, raw p, d.extract 171 172]
      twapProgram == some cfg.key &&
    pd.create ["market-0-twap".toUTF8, raw cfg.key, d.extract 172 173] twapProgram == some admin &&
    authority == admin && operator == admin &&
    ((d[265]? == some 1 && pool != raw systemProgram) ||
     (d[265]? == some 2 && pool == raw systemProgram && Controller.le64 d 257 == 0))

def validateSubledgerCustodyAdmin (pd : Pda) (m p : Pubkey) (pool : Info)
    (admin authority operator : Pubkey) : Bool :=
  let d := pool.data
  let mint := d.extract 8 40
  let vault := (pd.find ["vault".toUTF8, raw m] p).1
  pool.owner == subledgerProgram && d.size >= 272 && d.extract 0 8 == "SUBPOOL1".toUTF8 &&
    d.extract 40 48 == u64 0 && d[88]? == some 0 && d[90]? == some 0 &&
    d.extract 96 128 == raw m && d.extract 128 160 == raw p &&
    admin == pool.key && authority == admin && operator == admin &&
    d.extract 48 80 == raw (pd.find [raw vault, raw tokenProgram, mint] ataProgram).1 &&
    pd.create ["subledger_pool".toUTF8, mint, d.extract 40 48, raw m, raw p, d.extract 208 240,
      d.extract 88 89, d.extract 90 91, d.extract 248 256, d.extract 256 264,
      d.extract 264 272, d.extract 89 90] subledgerProgram == some pool.key

def validateConstrainedCustodyAdmin (pd : Pda) (g m p : Pubkey) (a : Info)
    (admin authority operator : Pubkey) : Bool :=
  if a.owner == twapProgram then validateTwapCustodyAdmin pd g m p a admin authority operator
  else validateSubledgerCustodyAdmin pd m p a admin authority operator

/-- SPL Token v3 Account::unpack permits frozen accounts. The return validators
    additionally require state 1, while donation lets the CPI enforce thawing. -/
private def unpacked (d : ByteArray) : Bool :=
  d.size == 165 && (d[108]? == some 1 || d[108]? == some 2) &&
    [72,109,129].all fun i => ((readU32 d i).toOption.getD 2) <= 1

private def clean (d : ByteArray) : Bool :=
  d[72]? == some 0 && Controller.le64 d 121 == 0 && d[129]? == some 0

def validateReclaimTokenAccounts (ctrl recipient : Pubkey) (t dst : Info) : Bool :=
  t.owner == tokenProgram && dst.owner == tokenProgram && t.key != dst.key &&
    unpacked t.data && unpacked dst.data && t.data[108]? == some 1 && dst.data[108]? == some 1 &&
    t.data.extract 32 64 == raw ctrl && dst.data.extract 32 64 == raw recipient &&
    t.data.extract 0 32 == dst.data.extract 0 32 && clean t.data

def validateProviderReturnTokenAccounts (ctrl provider : Pubkey) (t dst : Info) : Bool :=
  provider != ctrl && validateReclaimTokenAccounts ctrl provider t dst && clean dst.data

def validateControllerInsuranceReturn (ctrl gov : Pubkey) (t dst : Info) : Bool :=
  validateReclaimTokenAccounts ctrl gov t dst && clean dst.data && Controller.le64 t.data 64 == 0

private def transfer (fromKey toKey owner : Pubkey) (n : UInt64) (seeds : List Seeds) :=
  call tokenProgram [wr fromKey, wr toKey, sig owner] (one 3 ++ u64 n) seeds

/-- With distinct accounts a successful SPL transfer leaves exactly available - n. -/
def forwardExactAndCloseIfEmpty (ctrl rentTo transit dst : Pubkey) (s : Seeds)
    (available n : UInt64) : Option Plan := do
  guard (available >= n)
  let move := if n == 0 then [] else [transfer transit dst ctrl n [s]]
  return move ++ (if available == n then
    [call tokenProgram [wr transit, wr rentTo, sig ctrl] (one 9) [s]] else [])

def forwardAndCloseTokenAccount (ctrl rentTo transit dst : Pubkey) (s : Seeds)
    (available : UInt64) := forwardExactAndCloseIfEmpty ctrl rentTo transit dst s available available

theorem shortfall_rejected (c r t d : Pubkey) (s : Seeds) (a n : UInt64) (h : a < n) :
    forwardExactAndCloseIfEmpty c r t d s a n = none := by
  simp [forwardExactAndCloseIfEmpty, guard, UInt64.not_le.mpr h]

def processInitMarket (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  let [payer, g, c, m, mint, p, marker] := a | none
  guard (d[0]? == some 0 && payer.signer && m.signer)
  let s ← bindController e g c m p
  let (false, _) ← retiredMarketMarkerState e.pda marker p.key m.key | none
  return [call p.key [sig c.key, sw m.key, ro mint.key] d [s]]

def processGrantGenesisPool (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  let [g,c,pool,m,p,sub] := a | none
  guard (d.size == 0 && g.signer && sub.key == subledgerProgram && sub.executable)
  let s ← bindController e g c m p
  let remaining ← (readAssetInsuranceRemaining m.data e.slots 0 e.insurance).toOption
  if remaining != 0 then
    guard (keyOfNat (← (readAssetInsuranceAuthority m.data e.slots 0).toOption) == c.key &&
      keyOfNat (← (readAssetInsuranceOperator m.data e.slots 0).toOption) == c.key)
  return [.cpi (updateAssetAuthorityIx p.key c.key g.key m.key 0 4) [s],
    call sub.key [sig c.key, ro pool.key, wr m.key, ro p.key] (one 7) [s]]

def processAcceptMarketAuthority (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  let g::old::c::m::p::marker::tail := a | none
  guard (d.size == 0 && old.signer)
  let s ← bindController e g c m p
  let (false, _) ← retiredMarketMarkerState e.pda marker p.key m.key | none
  guard ((← (allSecondaryAssetsRetired m.data e.slots).toOption) &&
    (← (readPermissionlessMarketInitFee m.data).toOption) == 0)
  let funded := (← (readAssetInsuranceRemaining m.data e.slots 0 e.insurance).toOption) != 0
  let auth := keyOfNat (← (readAssetInsuranceAuthority m.data e.slots 0).toOption)
  let op := keyOfNat (← (readAssetInsuranceOperator m.data e.slots 0).toOption)
  guard ((!funded && auth == old.key) || (auth != old.key && auth == op))
  let backing := keyOfNat (← (readAssetBackingAuthority m.data e.slots 0).toOption)
  let admin := keyOfNat (← (readAssetAdmin m.data e.slots 0).toOption)
  if admin != old.key && admin != c.key then
    let [state] := tail | none
    guard (validateConstrainedCustodyAdmin e.pda g.key m.key p.key state admin auth op)
  else
    guard (tail.isEmpty && (auth == old.key || auth == c.key))
  let restore : Plan := if backing == old.key then
    [.cpi (updateAssetAuthorityIx p.key c.key old.key m.key 0 3) [s]] else []
  return .cpi (updateAuthorityIx p.key old.key c.key m.key) [s] :: restore

def processDonateInsurance (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  -- Rust consumes nine accounts and tolerates trailing accounts here.
  let donor::g::c::m::src::holding::vault::p::token::_ := a | none
  let n := Controller.le64 d 0
  guard (d.size == 8 && n != 0 && donor.signer && token.key == tokenProgram)
  let s ← bindController e g c m p
  guard (keyOfNat (← (readMarketAuthority m.data).toOption) == c.key &&
    keyOfNat (← (readAssetInsuranceAuthority m.data e.slots 0).toOption) == c.key &&
    keyOfNat (← (readAssetInsuranceOperator m.data e.slots 0).toOption) == c.key &&
    keyOfNat (← (readAssetAdmin m.data e.slots 0).toOption) == c.key)
  guard (unpacked src.data && unpacked holding.data &&
    src.data.extract 32 64 == raw donor.key && holding.data.extract 32 64 == raw c.key &&
    src.data.extract 0 32 == holding.data.extract 0 32 && Controller.le64 src.data 64 >= n)
  return [transfer src.key holding.key donor.key n [],
    call p.key [sig c.key, wr m.key, wr holding.key, wr vault.key, ro token.key]
      (encodeTopUpInsurance (← amountOfNat n.toNat)) [s]]

structure ReturnAccounts where
  governance : Pubkey
  ctrl : Pubkey
  market : Info
  dst : Info
  transit : Info
  vault : Pubkey
  vaultAuth : Pubkey
  ledger : Pubkey
  program : Pubkey
  seeds : Seeds

private def returns (e : Env) (a : List Info) : Option ReturnAccounts := do
  let [g,c,m,dst,t,v,va,l,p,tok] := a | none
  guard (m.writable && dst.writable && t.writable && v.writable && l.writable &&
    tok.key == tokenProgram && l.owner == p.key)
  return ⟨g.key,c.key,m,dst,t,v.key,va.key,l.key,p.key,← bindController e g c m p⟩

private def forward (e : Env) (r : ReturnAccounts) (total : Nat) : Option Plan := do
  guard (total != 0 && total < 2^64)
  forwardExactAndCloseIfEmpty r.ctrl r.dst.key r.transit.key r.dst.key r.seeds
    (← e.transitAfter r.transit.key) total.toUInt64

def rejectShutdownReturnAfterStaleResolutionMatures (e : Env) (m : Info) : Bool :=
  (permissionlessResolutionMatured m.data e.currentSlot e.clock).toOption == some false

private def withdraw (r : ReturnAccounts) (code : UInt8) (i : UInt16) (n : Nat) : Option Plan := do
  if n == 0 then return []
  let metas := [sig r.ctrl, wr r.market.key] ++ (if code == 52 then [wr r.ledger] else []) ++
    [wr r.transit.key, wr r.vault, ro r.vaultAuth, ro tokenProgram] ++
    (if code == 57 then [wr r.ledger] else [])
  return [call r.program metas (pushU128 (pushU16 (one code) i) (← amountOfNat n)) [r.seeds]]

def withdrawBackingEarnings (r : ReturnAccounts) (domain : UInt16) (n : Nat) := withdraw r 52 domain n
def withdrawBackingPrincipal (r : ReturnAccounts) (domain : UInt16) (n : Nat) := withdraw r 50 domain n

def rotateAssetRoleToController (r : ReturnAccounts) (i : UInt16) (kind : UInt8) : Step :=
  .cpi (updateAssetAuthorityIx r.program r.ctrl r.ctrl r.market.key i kind) [r.seeds]

private def checkProvider (r : ReturnAccounts) (provider : Pubkey) : Bool :=
  provider != systemProgram && validateProviderReturnTokenAccounts r.ctrl provider r.transit r.dst

def processReturnShutdownBacking (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  guard (d.size == 34)
  let domain := (← (readU16 d 0).toOption).toUInt16
  let principal ← (readU128 d 2).toOption
  let earnings ← (readU128 d 18).toOption
  let r ← returns e a
  guard (rejectShutdownReturnAfterStaleResolutionMatures e r.market)
  let provider ← (readAssetBackingAuthority r.market.data e.slots (domain.toNat / 2)).toOption
  guard (checkProvider r (keyOfNat provider))
  return (← withdrawBackingEarnings r domain earnings) ++
    (← withdrawBackingPrincipal r domain principal) ++ (← forward e r (principal + earnings))

private def isResolved (e : Env) (m : Info) :=
  (marketIsResolvedAndEmpty m.data e.mode e.capital e.portfolios).toOption == some true

private def returnInsurance (e : Env) (a : List Info) (d : ByteArray) (shutdown : Bool) :
    Option Plan := do
  guard (d.size == 2)
  let i := (← (readU16 d 0).toOption).toUInt16
  let r ← returns e (a.take 10)
  let tail := a.drop 10
  let m := r.market
  guard (keyOfNat (← (readMarketAuthority m.data).toOption) == r.ctrl)
  let auth := keyOfNat (← (readAssetInsuranceAuthority m.data e.slots i.toNat).toOption)
  let amount ← (readAssetInsuranceRemaining m.data e.slots i.toNat e.insurance).toOption
  guard (auth != systemProgram)
  let own := auth == r.ctrl
  guard (if own then validateControllerInsuranceReturn r.ctrl r.governance r.transit r.dst
    else checkProvider r auth)
  let mut before : Plan := []
  let mut after : Plan := []
  if shutdown then
    guard (i != 0 && rejectShutdownReturnAfterStaleResolutionMatures e m)
    let op := keyOfNat (← (readAssetInsuranceOperator m.data e.slots i.toNat).toOption)
    guard (op != systemProgram && (op == r.ctrl) == own &&
      (assetHasPositionOrLossState m.data e.slots i.toNat e.sides).toOption == some false)
    if own then
      let [shutdownOp] := tail | none
      let (expected, bump) := shutdownInsuranceOperatorAddress e.pda r.ctrl i
      guard (shutdownOp.key == expected)
      before := [.cpi (updateAssetAuthorityIx r.program r.ctrl expected m.key i 2)
        [r.seeds, operatorSeeds r.ctrl i ++ [one bump]]]
      after := [rotateAssetRoleToController r i 2]
    else guard tail.isEmpty
  else
    guard (tail.isEmpty && isResolved e m)
    let admin := keyOfNat (← (readAssetAdmin m.data e.slots i.toNat).toOption)
    if !own then
      guard (admin == r.ctrl)
      before := [rotateAssetRoleToController r i 1]
  return before ++ (← withdraw r 57 i amount) ++ after ++ (← forward e r amount)

def processReturnShutdownInsurance (e : Env) (a : List Info) (d : ByteArray) :=
  returnInsurance e a d true

def processReturnResolvedAssetInsurance (e : Env) (a : List Info) (d : ByteArray) :=
  returnInsurance e a d false

private def returnBacking (e : Env) (a : List Info) (i : UInt16) (admin : Option Info) :
    Option Plan := do
  let [g,c,m,dst,t,v,va,l,h,p,tok] := a | none
  guard (i.toNat < 32768 && h.key != l.key && h.writable && h.owner == p.key)
  let r ← returns e [g,c,m,dst,t,v,va,l,p,tok]
  guard (isResolved e m && keyOfNat (← (readMarketAuthority m.data).toOption) == c.key)
  let provider ← (readAssetBackingAuthority m.data e.slots i.toNat).toOption
  guard (checkProvider r (keyOfNat provider))
  let b ← (readAssetBackingBalances m.data e.slots i.toNat e.insurance.scale e.backing).toOption
  let total := b.long.principal + b.long.earnings + b.short.principal + b.short.earnings
  let rotate := match admin with
    | none => rotateAssetRoleToController r i 3
    | some old => Step.cpi (updateAssetAuthorityIx p.key old.key c.key m.key 0 3) [r.seeds]
  let short := { r with ledger := h.key }
  let domain := i * 2
  return [rotate] ++ (← withdrawBackingEarnings r domain b.long.earnings) ++
    (← withdrawBackingPrincipal r domain b.long.principal) ++
    (← withdrawBackingEarnings short (domain+1) b.short.earnings) ++
    (← withdrawBackingPrincipal short (domain+1) b.short.principal) ++ (← forward e r total)

def processReturnResolvedAssetBacking (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  let i := (← (readU16 d 0).toOption).toUInt16
  guard (d.size == 2 && i != 0)
  returnBacking e a i none

def processReturnResolvedAsset0Backing (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  let g::c::old::rest := a | none
  guard (d.size == 0 && (old.key == c.key || old.signer))
  returnBacking e (g::c::rest) 0 (some old)

def processCloseResolvedPortfolio (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  let g::c::m::port::p::tail := a | none
  guard (d.size == 0 && m.writable && port.writable)
  let s ← bindController e g c m p
  let id ← MetaWire.word (raw port.key) 0 32
  let snap ← (readPortfolioRewardSnapshotForCleanup port.data id e.portfolioId).toOption
  guard (keyOfNat snap.marketGroup == m.key)
  let mut archive : Plan := []
  if tail.isEmpty then
    guard (!Accounting.hasRewardTelemetry snap.counters)
  else
    let [payer, dst, residual, system, marker] := tail | none
    guard (payer.signer && payer.writable && dst.writable && residual.key == residualProgram &&
      residual.executable && system.key == systemProgram)
    let (retired, _) ← retiredMarketMarkerState e.pda marker p.key m.key
    let seeds := ["rd_portfolio_archive".toUTF8, raw p.key, raw m.key,
      raw (keyOfNat snap.owner), raw port.key]
    guard ((e.pda.find seeds residualProgram).1 == dst.key)
    if !retired then
      archive := [call residualProgram [sw payer.key, sig c.key, ro g.key, wr dst.key,
        ro m.key, ro port.key, ro p.key, ro system.key] (one 7) [s]]
  return archive ++ [call p.key [sig c.key, wr m.key, wr port.key] (one 8) [s]]

def processCloseMarketAndReclaim (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  let g::c::m::va::v::t::dst::p::token::system::marker::tail := a | none
  guard (d.size == 0 && g.signer && g.writable && c.writable && m.writable &&
    v.writable && t.writable && dst.writable && marker.writable &&
    token.key == tokenProgram && system.key == systemProgram &&
    c.owner == system.key && c.data.size == 0 && validateReclaimTokenAccounts c.key g.key t dst)
  let s ← bindController e g c m p
  let (existsMarker, bump) ← retiredMarketMarkerState e.pda marker p.key m.key
  let mut extras : List AccountMeta := []
  let mut other : Plan := []
  if !tail.isEmpty then
    let [v2,t2,d2] := tail | none
    guard (v2.writable && t2.writable && d2.writable &&
      validateReclaimTokenAccounts c.key g.key t2 d2)
    extras := [wr v2.key, wr t2.key]
    other ← forwardAndCloseTokenAccount c.key g.key t2.key d2.key s (← e.transitAfter t2.key)
  let metas := [sw c.key, wr m.key, wr v.key, ro va.key, wr t.key, ro token.key] ++ extras
  let mut mark : Plan := []
  if !existsMarker then
    let seeds := retiredSeeds p.key m.key ++ [one bump]
    mark := (← createPda c marker system seeds s 72 (e.rent 72)) ++
      [.writeMarker marker.key (markerBytes p.key m.key)]
  let primary ← forwardAndCloseTokenAccount c.key g.key t.key dst.key s (← e.transitAfter t.key)
  return [call p.key metas (one 13) [s]] ++ mark ++ primary ++ other ++
    pay c.key g.key (← e.recovered) s

private def account (a : Info) : Controller.Account := ⟨raw a.key, a.signer, a.writable⟩

/-- Bind the existing admin policy to the actual market account and PDA inputs. -/
def processProxyAdmin (e : Env) (a : List Info) (d : ByteArray) : Option Plan := do
  let g::c::m::p::tail := a | none
  let s ← bindController e g c m p
  let ctx : Controller.Context := {
    governance := account g
    controller := account c
    market := account m
    program := raw p.key
    marketOwner := raw m.owner
    executable := p.executable
    controllerAddress := fun _ _ _ => raw (controllerAddress e.pda g.key m.key p.key).1
    witnessAddress := fun _ i id => raw (assetGenerationWitnessAddress e.pda m.key i id).1
    tradeFeeBps := (readTradeFeeBaseBps m.data).toOption.map Nat.toUInt64
    resolvePolicy := (readPermissionlessResolvePolicy m.data).toOption.map
      fun (stale,delay) => (stale.toUInt64, delay.toUInt64)
    generation := fun i => match readAssetMarketId m.data e.slots i.toNat e.marketId with
      | .ok id => .configured id.toUInt64
      | .error .invalidAsset => .invalidAsset
      | .error _ => .readError
    insuranceRoles := fun i => do
      let auth ← (readAssetInsuranceAuthority m.data e.slots i.toNat).toOption
      let op ← (readAssetInsuranceOperator m.data e.slots i.toNat).toOption
      return (raw (keyOfNat auth), raw (keyOfNat op))
  }
  let requested ← Controller.processProxyAdmin ctx d (tail.map account).toArray
  let metas ← requested.toList.mapM fun x => do
    let n ← MetaWire.word x.key 0 32
    pure (⟨keyOfNat n,x.signer,x.writable⟩ : AccountMeta)
  return [call p.key metas d [s]]

def processInstruction (e : Env) (a : List Info) (input : ByteArray) : Option Plan := do
  let tag : UInt8 ← input[0]?
  let d := input.extract 1 input.size
  match tag with
  | 0 => processProxyAdmin e a d
  | 1 => processInitMarket e a d
  | 2 => processGrantGenesisPool e a d
  | 3 => processAcceptMarketAuthority e a d
  | 4 => processDonateInsurance e a d
  | 5 => processCloseMarketAndReclaim e a d
  | 6 => processReturnShutdownBacking e a d
  | 7 => processReturnResolvedAsset0Backing e a d
  | 8 => processReturnShutdownInsurance e a d
  | 9 => processReturnResolvedAssetInsurance e a d
  | 10 => processReturnResolvedAssetBacking e a d
  | 11 => processCloseResolvedPortfolio e a d
  | _ => none

end DecisionGov.ControllerWire
