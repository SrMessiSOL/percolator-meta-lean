import DecisionGov.BookExecution
import DecisionGov.ControllerWire

/-!
Custody handlers in percolator-meta d1a147c, twap-program/src/lib.rs.
These are pure successful-path plans. Account snapshots, executable flags,
PDA syscalls and the v16 layout come from a trusted runtime. For tag 19 the
caller supplies transit bytes observed immediately after Percolator tag 57.
Execute calls in order and commit writes only if all privilege, signer, SPL
and downstream program checks succeed. None combines all refusal codes.
-/
set_option autoImplicit false
namespace DecisionGov.TwapCustody
open TwapWire
open Setup (systemProgram tokenProgram)
open MetaWire (le word)
open LegacyVote (Account)
open LegacyBallot (Call)

def controllerProgram := ControllerWire.raw ControllerWire.controllerProgram
def subledgerProgram := ControllerWire.raw ControllerWire.subledgerProgram

structure Layout where
  market : BookExecution.MarketLayout
  capital : Nat
  portfolios : Nat

private def remaining (l : Layout) (slab : Account) (i : UInt8) :=
  (AccountWire.readAssetInsuranceRemaining slab.data l.market.slots i.toNat
    l.market.insurance).toOption

private def resolved (l : Layout) (slab : Account) :=
  (AccountWire.marketIsResolvedAndEmpty slab.data l.market.mode l.capital l.portfolios).toOption

private def expectedController (r : Runtime) (gov : ByteArray) (slab p : Account) :=
  (r.find controllerProgram ["market-controller".toUTF8,gov,slab.key,p.key]).1

private def verify (r : Runtime) (cfg auth slab p : Account) :
    Option (Config × List ByteArray) := do
  guard (cfg.owner == r.program)
  let c ← Config.deserialize cfg.data
  guard (slab.key == c.marketSlab && p.key == c.percolatorProgram)
  let seeds := authoritySeeds cfg.key ++ [ByteArray.mk #[c.authorityBump]]
  guard (r.create r.program seeds == some auth.key)
  return (c,seeds)

private def configWrites (cfg : Account) (c : Config) : Option (List Account) := do
  guard cfg.writable
  return [{ cfg with data := ← c.serialize cfg.data }]

private def ro (a : Account) := (a.key,false,false)
private def sig (a : Account) := (a.key,true,false)
private def wr (a : Account) := (a.key,false,true)

def replacePrincipal (floor previous fresh : Nat) : Option Nat :=
  if floor < max128 ∧ previous <= floor ∧ fresh <= max64 ∧ floor - previous + fresh <= max128
  then some (floor - previous + fresh) else none

theorem rehandoff_preserves_buffer {floor previous fresh updated : Nat}
    (ok : replacePrincipal floor previous fresh = some updated) :
    previous ≤ floor ∧ fresh ≤ updated ∧ updated - fresh = floor - previous ∧ updated ≤ max128 := by
  unfold replacePrincipal at ok
  split at ok
  · have eq := Option.some.inj ok
    omega
  · contradiction

/-- On a new binding the floor can only increase, except for the uninitialized
    sentinel. A current-layout rehandoff replaces exactly the old principal. -/
private def bindPool (c : Config) (pool : ByteArray) (principal size : Nat) : Option Config := do
  guard (size >= 264 && principal <= max64 && (c.custodyPool == systemProgram || c.custodyPool == pool))
  let mut floor := c.reservedFloor
  if size >= 272 && c.custodyPool == pool then
    floor ← replacePrincipal floor c.custodyPrincipal principal
  else if floor == max128 || floor < principal then
    floor := principal
  let bound := { c with custodyPool := pool, reservedFloor := floor }
  if size < 272 then return bound
  return { bound with custodyMode := 1, custodyPrincipal := principal, rehandoffPending := false }

/-- The public handlers supply either a Squads signer or the signing subledger
    pool. The optional principal is the pool's attestation in the latter CPI. -/
def processAcceptCustody (r : Runtime) (l : Layout) (vault admin cfg auth slab p : Account)
    (source : Option Nat) : Option Plan := do
  guard admin.signer
  let (c,seeds) ← verify r cfg auth slab p
  guard (vault.key == squadsDefaultVault r c.squadsMultisig)
  let mut writes := []
  if let some principal := source then
    guard (admin.owner == subledgerProgram)
    let established := cfg.data.size >= 272 && c.custodyMode == 1 &&
      c.custodyPool == admin.key && c.rehandoffPending
    guard (vault.signer || established)
    writes ← configWrites cfg (← bindPool c admin.key principal cfg.data.size)
  else
    guard (admin == vault && vault.signer && c.custodyPool == systemProgram &&
      remaining l slab c.market0Domain == some 0)
    if cfg.data.size >= 272 then
      writes ← configWrites cfg { c with custodyMode := 2 }
  let marketAuth := le (← (AccountWire.readMarketAuthority slab.data).toOption) 32
  guard (marketAuth == vault.key || marketAuth == expectedController r vault.key slab p)
  -- The old administrator must still be authorized for both insurance rotations.
  let rotate := fun kind => (⟨p.key,[sig admin,sig auth,wr slab],
    ByteArray.mk #[65,0,0,kind] ++ auth.key,seeds⟩ : Call)
  return { writes, calls := [rotate 2,rotate 1,rotate 0] }

/-- Tag 3 consumes the first five accounts, as in the original iterator. -/
def processAcceptOperator (r : Runtime) (l : Layout) (a : List Account) (d : ByteArray) :
    Option Plan := do
  let vault::cfg::auth::slab::p::_ := a | none
  guard (d.size == 0)
  processAcceptCustody r l vault vault cfg auth slab p none

/-- Tag 15 requires exactly six accounts and the pool principal as u128. -/
def processAcceptFromSubledger (r : Runtime) (l : Layout) (a : List Account) (d : ByteArray) :
    Option Plan := do
  let [vault,pool,cfg,auth,slab,p] := a | none
  guard (d.size == 16)
  processAcceptCustody r l vault pool cfg auth slab p (some (← word d 0 16))

private def assertion (pool : Account) (tag : UInt8) : Call :=
  ⟨subledgerProgram,[ro pool],ByteArray.mk #[tag],[]⟩

/-- Tag 16. Squads can return custody directly. Without that signature, either
    prove resolution or atomically return custody and withdraw for the owner. -/
def processReturnToSubledger (r : Runtime) (l : Layout) (a : List Account) (d : ByteArray) :
    Option Plan := do
  let vault::cfg::auth::pool::slab::p::sub::tail := a | none
  guard (sub.key == subledgerProgram && r.executable sub.key)
  let (c,seeds) ← verify r cfg auth slab p
  guard (vault.key == squadsDefaultVault r c.squadsMultisig && c.custodyPool != systemProgram &&
    c.custodyPool == pool.key)
  let accept : Call := ⟨sub.key,[sig auth,ro pool,wr slab,ro p],le 7 1,seeds⟩
  if vault.signer then
    guard (tail.isEmpty && d.size == 0)
    return { calls := [accept] }
  guard (r.executable p.key && slab.owner == p.key)
  if ← resolved l slab then
    guard (tail.isEmpty && d.size == 0)
    let insurance ← remaining l slab c.market0Domain
    let checks := if insurance == 0 then [] else [assertion pool 11]
    return { calls := checks ++ [accept] }
  let [owner,pos,dst,holding,percVault,vaultAuth,tok] := tail | none
  guard (d.size == 16 && cfg.data.size >= 272 && c.custodyMode == 1 && !c.rehandoffPending &&
    owner.signer && pool.writable && pos.writable && dst.writable && holding.writable &&
    percVault.writable && cfg.writable && tok.key == tokenProgram)
  let metas := [sig owner,wr pool,wr pos,wr dst,wr holding,wr slab,wr percVault,
    ro vaultAuth,ro p,ro tok]
  let withdraw : Call := ⟨sub.key,metas,le 13 1 ++ d,[]⟩
  return { calls := [accept,withdraw]
           writes := ← configWrites cfg { c with rehandoffPending := true } }

private def insuranceRoles (l : Layout) (slab auth : Account) : Bool :=
  let slots := l.market.slots
  let matchesKey := fun (x : AccountWire.Read Nat) => x.toOption.map (le · 32) == some auth.key
  matchesKey (AccountWire.readAssetInsuranceAuthority slab.data slots 0) &&
    matchesKey (AccountWire.readAssetInsuranceOperator slab.data slots 0) &&
    matchesKey (AccountWire.readAssetAdmin slab.data slots 0)

/-- Tag 19 requires a controller-governed empty resolved market. A pool-bound
    withdrawal requires the subledger's no-principal assertion to succeed.
    Check the actual SPL balance after withdrawal before planning the transfer. -/
def processReturnResolvedProtocolInsurance (r : Runtime) (l : Layout)
    (afterWithdrawal : ByteArray → Option ByteArray) (a : List Account) (d : ByteArray) :
    Option Plan := do
  let [cfg,auth,pool,slab,transit,dst,percVault,vaultAuth,p,sub,tok] := a | none
  guard (d.size == 0 && slab.writable && transit.writable && dst.writable && percVault.writable &&
    sub.key == subledgerProgram && r.executable sub.key && tok.key == tokenProgram &&
    r.executable p.key && slab.owner == p.key)
  let (c,seeds) ← verify r cfg auth slab p
  guard (c.market0Domain == 0)
  let bound := c.custodyPool != systemProgram
  if bound then
    guard (pool.owner == subledgerProgram && pool.key == c.custodyPool)
  else
    guard (c.custodyMode == 2 && c.custodyPrincipal == 0 && pool.key == systemProgram)
  let gov := squadsDefaultVault r c.squadsMultisig
  let controller := expectedController r gov slab p
  guard (le (← (AccountWire.readMarketAuthority slab.data).toOption) 32 == controller &&
    resolved l slab == some true && insuranceRoles l slab auth)
  let amount ← remaining l slab 0
  guard (amount > 0 && amount <= max64 && transit.key != dst.key && transit.owner == tokenProgram)
  let state ← unpackToken transit.data
  guard (state.state == 1 && state.owner == auth.key && state.amount == 0 && state.clean)
  validateCleanOwnerTokenAccount dst gov state.mint
  let checks := if bound then [assertion pool 10] else []
  let metas := [sig auth,wr slab,wr transit,wr percVault,ro vaultAuth,ro tok]
  let withdraw : Call := ⟨p.key,metas,le 57 3 ++ le amount 16,seeds⟩
  let actual ← unpackToken (← afterWithdrawal transit.key)
  guard (actual.amount == amount)
  let route := [wr transit,wr dst,sig auth]
  let transfer : Call := ⟨tok.key,route,le 3 1 ++ le amount 8,seeds⟩
  let close : Call := ⟨tok.key,route,le 9 1,seeds⟩
  return { calls := checks ++ [withdraw,transfer,close] }

/-- Tag 20 delegates the resolved-state, backing balances and provider checks
    to market-controller tag 7. This call includes the current admin signer. -/
def processReturnResolvedAsset0Backing (r : Runtime) (a : List Account) (d : ByteArray) :
    Option Plan := do
  let [cfg,auth,gov,ctrl,slab,dst,transit,percVault,vaultAuth,long,short,p,cp,tok] := a | none
  guard (d.size == 0 && slab.writable && dst.writable && transit.writable && percVault.writable &&
    long.writable && short.writable && cp.key == controllerProgram && r.executable cp.key &&
    tok.key == tokenProgram && r.executable p.key && slab.owner == p.key)
  let (c,seeds) ← verify r cfg auth slab p
  guard (c.market0Domain == 0 && c.custodyPool == systemProgram &&
    gov.key == squadsDefaultVault r c.squadsMultisig &&
    ctrl.key == expectedController r gov.key slab p)
  let metas := [ro gov,ro ctrl,sig auth,wr slab,wr dst,wr transit,wr percVault,
    ro vaultAuth,wr long,wr short,ro p,ro tok]
  return { calls := [⟨cp.key,metas,le 7 1,seeds⟩] }

/-- Tag 17 consumes the first nine accounts. As in Rust, unpacking accepts
    frozen accounts here. SPL enforces transfer eligibility during the CPI. -/
def processDonateInsurance (r : Runtime) (a : List Account) (d : ByteArray) : Option Plan := do
  let donor::cfg::auth::src::holding::slab::percVault::p::tok::_ := a | none
  guard (d.size == 8 && donor.signer && tok.key == tokenProgram && r.executable p.key)
  let n ← word d 0 8
  guard (n != 0)
  let (_,seeds) ← verify r cfg auth slab p
  let source ← unpackToken src.data
  let target ← unpackToken holding.data
  guard (source.owner == donor.key && target.owner == auth.key && source.mint == target.mint &&
    source.amount >= n)
  let transfer : Call := ⟨tok.key,[wr src,wr holding,sig donor],le 3 1 ++ d,[]⟩
  let topUp : Call := ⟨p.key,[sig auth,wr slab,wr holding,wr percVault,ro tok],
    le 9 1 ++ le n 16,seeds⟩
  return { calls := [transfer,topUp] }

/-- Route all tags from the pinned TWAP entry point, including the auction
    and the existing setup, policy, bidding and exit handlers. -/
def processInstruction (r : Runtime) (l : Layout) (now : UInt64)
    (afterWithdrawal : ByteArray → Option ByteArray) (a : List Account) (ix : ByteArray) :
    Option Plan := do
  let tag : UInt8 ← ix[0]?
  let d := ix.extract 1 ix.size
  match tag with
  | 3 => processAcceptOperator r l a d
  | 15 => processAcceptFromSubledger r l a d
  | 16 => processReturnToSubledger r l a d
  | 17 => processDonateInsurance r a d
  | 19 => processReturnResolvedProtocolInsurance r l afterWithdrawal a d
  | 20 => processReturnResolvedAsset0Backing r a d
  | _ => BookExecution.processInstruction r l.market now a ix

end DecisionGov.TwapCustody
