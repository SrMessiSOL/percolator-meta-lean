import DecisionGov.Escrow

/-!
A second funding mode for Genesis. The program owns the Percolator receipt
through GEN1. Nominal voting weight can change only when the paired insurance
operation succeeds. Quote from this path never funds the LP.
-/
set_option autoImplicit false
namespace DecisionGov.Insured
open LeanSVM LeanSVM.AccountView DecisionGov.Escrow

/-- SolInstruction, ten metas, ten infos, 24 bytes of data, signer seeds.
    Each CPI sends just the accounts required by the pinned instruction. -/
@[inline] def info (buf index : Ptr) (acct : AccountView) (w s : UInt8) : SolanaM Unit := do
  CPI.writeMeta (buf + 40 + index * 16) acct w s
  CPI.writeAccountInfo (buf + 200 + index * 56) acct

@[inline] def invoke (buf : Ptr) (ins c : AccountView) (bump : UInt8)
    (count bytes : UInt64) : SolanaM Unit := do
  let signers ← CPI.writePdaSigner3 (buf + 784) 0x314e4547 (keyPtr c) bump
  CPI.writeInstruction buf (keyPtr ins) (buf + 40) count (buf + 760) bytes
  let result ← sysInvokeSignedC buf (buf + 200) count signers 1
  SolanaM.require (result == 0) result

/-- Both sides of the link must agree on program identities and addresses.
    The configuration signer chooses the deployments. A client must check
    those choices against its own allowlist before participating. -/
@[noinline] def programs (c ins core pool market : AccountView) : SolanaM Unit := do
  check ((← dataLen c) == 384)
  same (dataPtr c + 256) (keyPtr ins)
  same (dataPtr c + 288) (keyPtr core)
  same (dataPtr c + 320) (keyPtr pool)
  same (dataPtr c + 352) (keyPtr market)
  check (← isExecutable ins)
  check (← isExecutable core)
  same (ownerPtr pool) (keyPtr ins)
  check ((← dataLen pool) == 168)
  check ((← readDataU32 pool 0) == 0x50534e49)
  check ((← readDataU8 pool 5) == 0)
  same (dataPtr pool + 24) (keyPtr core)
  same (dataPtr pool + 88) (keyPtr market)
  same (dataPtr pool + 120) (dataPtr c + 80)
  same (ownerPtr market) (keyPtr core)
  check ((← dataLen market) >= 456)
  check ((← readDataU32 market 0) == 0x50544b4d)
  same (dataPtr market + 112) (keyPtr pool)
  check ((← readDataU64 pool 160) == (← readDataU64 market 8))

@[noinline] def venue (pool dex market coreVault core : AccountView) : SolanaM Unit := do
  same (ownerPtr dex) (keyPtr core)
  check ((← dataLen dex) >= 80)
  check ((← readDataU32 dex 0) == 0x58454450)
  same (dataPtr pool + 56) (keyPtr dex)
  same (dataPtr market + 16) (keyPtr dex)
  same (dataPtr dex + 8) (dataPtr pool + 120)
  same (dataPtr dex + 40) (keyPtr coreVault)

/-- One persistent insurance receipt per ballot. A new receipt signs only
    on first use. The program never gives the voter authority over it. -/
@[noinline] def receiptOf (r b pool auth : AccountView) : SolanaM Unit := do
  same (keyPtr r) (dataPtr b + 128)
  check ((← readDataU32 r 0) == 0x52534e49)
  same (dataPtr r + 16) (keyPtr pool)
  same (dataPtr r + 48) (keyPtr auth)

@[noinline] def addPrincipal (c b : AccountView) (qty : UInt64) : SolanaM Unit := do
  let principal ← readDataU64 b 72
  let outstanding ← readDataU64 c 192
  check ((← getClockSlot) < (← readDataU64 c 152))
  check (principal <= outstanding && outstanding + qty > outstanding)
  writeDataU64 c 192 (outstanding + qty)
  writeDataU64 b 72 (principal + qty)

@[noinline] def retirePrincipal (c b r : AccountView) : SolanaM Unit := do
  let principal ← readDataU64 b 72
  let outstanding ← readDataU64 c 192
  check (principal > 0 && principal <= outstanding)
  check ((← readDataU64 r 8) == 0)
  writeDataU64 c 192 (outstanding - principal)
  writeDataU64 b 72 0

/-- The 15 accounts are distinct. Percolator receives the inner accounts
    in exactly the order of Deposit and Withdraw in Insurance/Impl. -/
@[noinline] def run (input : Ptr) : SolanaM Unit := do
  let c := Input.firstAccount input
  let b ← nextCursor c
  let who ← nextCursor b
  let m ← nextCursor who
  let v ← nextCursor m
  let auth ← nextCursor v
  let tok ← nextCursor auth
  let wallet ← nextCursor tok
  let ins ← nextCursor wallet
  let core ← nextCursor ins
  let pool ← nextCursor core
  let dex ← nextCursor pool
  let market ← nextCursor dex
  let coreVault ← nextCursor market
  let r ← nextCursor coreVault
  let tailPtr ← nextCursor r
  AccountView.requireNonDup c
  AccountView.requireNonDup b
  AccountView.requireNonDup who
  AccountView.requireNonDup m
  AccountView.requireNonDup v
  AccountView.requireNonDup auth
  AccountView.requireNonDup tok
  AccountView.requireNonDup wallet
  AccountView.requireNonDup ins
  AccountView.requireNonDup core
  AccountView.requireNonDup pool
  AccountView.requireNonDup dex
  AccountView.requireNonDup market
  AccountView.requireNonDup coreVault
  AccountView.requireNonDup r
  let n ← rawLoadU64 tailPtr
  check (n > 0)
  let ix := tailPtr + 8
  let pid := ix + n
  let op ← loadU8 ix 0
  check ((op == 12 && n == 17) || (op == 13 && n == 9) ||
         (op >= 14 && op <= 16 && n == 1))
  config c pid
  AccountView.requireWritable c
  programs c ins core pool market
  venue pool dex market coreVault core
  ballot c b who pid
  CPI.checkTokenProg tok
  let bump ← custody c auth pid
  same (dataPtr c + 80) (keyPtr m)
  same (dataPtr c + 112) (keyPtr v)
  vault v m auth tok
  tokenAccount wallet m who tok
  AccountView.requireWritable r
  same (ownerPtr r) (keyPtr ins)
  check ((← dataLen r) == 128)
  let first ← zeroKey (dataPtr b + 128)
  if first then
    check (op == 12 && (← readDataU32 r 0) == 0)
    AccountView.requireSigner r
    pubkeyCopy (dataPtr b + 128) (keyPtr r)
  else receiptOf r b pool auth
  let shares ← readDataU64 r 8
  let buf ← stackAlloc 856
  let args := buf + 760
  if op != 12 then
    check ((← readDataU64 b 80) == 0)
    check ((← readDataU64 b 72) > 0 && shares > 0)
  if op == 16 then
    -- Cancel a queued request.
    info buf 0 r 1 0
    info buf 1 auth 0 1
    storeU8 args 0 5
    invoke buf ins c bump 2 1
    check ((← readDataU64 r 88) == 0)
    return
  info buf 0 pool 1 0
  info buf 1 r 1 (if first then 1 else 0)
  info buf 2 auth 0 1
  if op == 15 then
    info buf 3 market 0 0
    storeU8 args 0 4
    storeU64 args 1 shares
    invoke buf ins c bump 4 9
    check ((← readDataU64 r 88) == shares)
    return
  if op == 14 then
    -- Insurance validates zero worth, including any fronted balance.
    info buf 3 market 0 0
    storeU8 args 0 6
    invoke buf ins c bump 4 1
    retirePrincipal c b r
    return
  info buf 3 dex 1 0
  info buf 4 market 1 0
  info buf 6 m 0 0
  info buf 7 coreVault 1 0
  info buf 8 tok 0 0
  info buf 9 core 0 0
  let amount ← loadU64 ix 1
  check (amount > 0)
  let transient ← readDataU64 v 64
  let balance ← readDataU64 wallet 64
  if op == 12 then
    let minShares ← loadU64 ix 9
    check (minShares > 0 && (← readDataU64 r 88) == 0)
    addPrincipal c b amount
    CPI.tokenTransferChecked tok wallet m v who amount (← readDataU8 m 44)
    -- Construct the source info after its balance changed.
    info buf 5 v 1 0
    storeU8 args 0 1
    storeU64 args 1 amount
    storeU64 args 9 minShares
    invoke buf ins c bump 10 17
    receiptOf r b pool auth
    let afterShares ← readDataU64 r 8
    check (afterShares > shares && afterShares - shares >= minShares)
    check (amount <= balance && (← readDataU64 wallet 64) == balance - amount)
  else
    -- Payout goes straight to the signer's own quote account. No par promise.
    info buf 5 wallet 1 0
    storeU8 args 0 2
    storeU64 args 1 shares
    storeU64 args 9 amount
    invoke buf ins c bump 10 17
    let payout ← readDataU64 wallet 64
    check (payout > balance && payout - balance >= amount)
    retirePrincipal c b r
  check ((← readDataU64 v 64) == transient)

def entrypoint (input : Ptr) : SolanaM Unit := do
  if (← Input.numAccounts input) == 15 then return ← run input
  Escrow.entrypoint input

end DecisionGov.Insured
