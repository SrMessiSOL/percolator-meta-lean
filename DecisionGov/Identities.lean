import DecisionGov.AccountKeys

set_option autoImplicit false
namespace DecisionGov.Adapter
open LeanSVM LeanSVM.AccountView

/-- Authenticity is independent of the transaction data supplied by a relayer.
    f, s and t are full, bounded and owned by the pinned programs. -/
@[inline] def identities (v e f s t : AccountView) : SolanaM Unit := do
  let work ← stackAlloc 184
  let dao := dataPtr f + 117
  let multisig := dataPtr s + 8
  let sq := ownerPtr s
  storeU64 work 120 0x67697369746c756d -- multisig
  storeU64 work 128 0x6c61736f706f7270 -- proposal
  storeU64 work 136 0x746361736e617274 -- transaction
  storeU64 work 144 0x6e6f69
  storeU64 work 152 0x746c756176       -- vault
  storeU64 work 160 0x6172656d65687065 -- ephemeral_signer
  storeU64 work 168 0x72656e6769735f6c
  storeU64 work 176 0
  -- F = Futarchy(proposal, S)
  seed work 0 (work + 128) 8
  seed work 16 (keyPtr s) 32
  requirePda work 2 (ownerPtr f) (keyPtr f)
  check ((← loadU8 work 112) == (← readDataU8 f 149))
  -- M = Squads(multisig, multisig, DAO)
  seed work 0 (work + 120) 8
  seed work 16 (work + 120) 8
  seed work 32 dao 32
  requirePda work 3 sq multisig
  -- T, S have the same transaction index under M.
  seed work 16 multisig 32
  seed work 32 (work + 136) 11
  seed work 48 (dataPtr s + 40) 8
  requirePda work 4 sq (keyPtr t)
  check ((← loadU8 work 112) == (← readDataU8 t 80))
  seed work 64 (work + 128) 8
  requirePda work 5 sq (keyPtr s)
  check ((← loadU8 work 112) == (← readDataU8 s 57))
  -- V = vault zero. E = transaction-specific ephemeral signer zero.
  seed work 32 (work + 152) 5
  seed work 48 (work + 176) 1
  requirePda work 4 sq (keyPtr v)
  check ((← loadU8 work 112) == (← readDataU8 t 82))
  seed work 16 (keyPtr t) 32
  seed work 32 (work + 160) 16
  requirePda work 4 sq (keyPtr e)
  check ((← loadU8 work 112) == (← readDataU8 t 87))

end DecisionGov.Adapter
