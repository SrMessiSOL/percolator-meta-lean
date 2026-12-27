/** Offline cross-check of the checked-in Lean vectors using @solana/web3.js 1.98.4. */
const { PublicKey, TransactionMessage, TransactionInstruction } = require('@solana/web3.js')
const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const key = n => new PublicKey(Buffer.alloc(32, n))
const bytes = (...xs) => Buffer.from(xs)
const u64 = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b }
const u32 = n => { const b = Buffer.alloc(4); b.writeUInt32LE(n); return b }
const squash = x => x instanceof PublicKey ? x.toBuffer() : Buffer.from(x)
const cat = (...items) => Buffer.concat(items.map(squash))
const pda = (owner, ...seeds) => PublicKey.findProgramAddressSync(seeds.map(squash), owner)
const squadsOwner = new PublicKey('SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf')
const metaOwner = new PublicKey('FUTARELBfJfQ8RDGhg1wdhddq1odMAJUePHFuBYfUxKq')

/** Build just the inner instruction and public addresses. No secret keys or RPC. */
function buildWeightAction({dao, index, program, output, target, weight, expiresAt}) {
  if (!Number.isInteger(weight) || weight < 0 || weight > 10000) throw Error('Invalid weight')
  if (typeof index !== 'bigint' || typeof expiresAt !== 'bigint') throw Error('Use bigint for u64')
  const [multisig] = pda(squadsOwner, 'multisig', 'multisig', dao)
  const seeds = ['multisig', multisig, 'transaction', u64(index)]
  const [transaction, tb] = pda(squadsOwner, ...seeds)
  const [squads, sb] = pda(squadsOwner, ...seeds, 'proposal')
  const [futarchy, fb] = pda(metaOwner, 'proposal', squads)
  const [vault, vb] = pda(squadsOwner, 'multisig', multisig, 'vault', bytes(0))
  const [ephemeral, eb] = pda(squadsOwner, 'multisig', transaction, 'ephemeral_signer', bytes(0))
  const data = cat(bytes(1), target, u64(weight), u64(expiresAt))
  const keys = [vault, ephemeral, futarchy, squads, transaction, output].map((pubkey, i) =>
    ({pubkey, isSigner: i < 2, isWritable: i === 0 || i === 5}))
  const ix = new TransactionInstruction({programId:program, keys, data})
  return {ix, vault, ephemeral, multisig, transaction, squads, futarchy, tb, sb, fb, vb, eb}
}
module.exports = {buildWeightAction}

if (require.main === module) {
  const dao = pda(metaOwner, 'dao', key(7), u64(1))[0]
  const program = key(14), output = key(15), target = key(16)
  const args = {dao, index:42n, program, output, target, weight:500, expiresAt:20000n}
  const {ix, vault, ephemeral, multisig, transaction, squads, futarchy, tb, sb, fb, vb, eb} =
    buildWeightAction(args)
  const msg = new TransactionMessage({
    payerKey:vault, recentBlockhash:key(42).toBase58(), instructions:[ix]
  }).compileToV0Message()
  const ci = msg.compiledInstructions[0]
  const { numRequiredSignatures: num, numReadonlySignedAccounts: ro,
    numReadonlyUnsignedAccounts: ru } = msg.header
  const writableUnsigned = msg.staticAccountKeys.length - num - ru
  assert.deepEqual([num, num-ro, writableUnsigned], [2, 1, 1])
  assert.equal(ci.programIdIndex, 3)
  assert.deepEqual(ci.accountKeyIndexes, [0,1,4,5,6,2])
  assert.equal(msg.addressTableLookups.length, 0)
  assert.throws(() => buildWeightAction({...args,weight:10001}))
  const proposalTag = Buffer.from('1a5ebdbb74883521','hex')
  // Only the fields used by this adapter carry meaningful fixture values.
  const futarchyData = cat(proposalTag, u32(7), key(5), u64(1010), bytes(2), key(21), key(22),
    dao, bytes(fb), key(42), u32(600), squads, Buffer.alloc(136))
  const squadsData = cat(proposalTag, multisig, u64(42), bytes(3), u64(2010), bytes(sb),
    u32(1), dao, Buffer.alloc(168))
  const transactionData = cat(Buffer.from('a8faa264510ea2cf','hex'), multisig, key(29),
    u64(42), bytes(tb,0,vb), u32(1), bytes(eb,num,num-ro,writableUnsigned),
    u32(msg.staticAccountKeys.length), ...msg.staticAccountKeys, u32(1), bytes(ci.programIdIndex),
    u32(ci.accountKeyIndexes.length), Buffer.from(ci.accountKeyIndexes), u32(ci.data.length), ci.data, u32(0))
  assert.deepEqual([futarchyData.length,squadsData.length,transactionData.length], [354,262,391])
  const vectors = {vault,ephemeral,futarchy,squads,transaction,output,program,dao,target,
    metaOwner,squadsOwner,futarchyData,squadsData,transactionData,ixData:ix.data}
  const defs = Object.entries(vectors).map(([n,z]) =>
    'def '+n+' : ByteArray := ⟨#['+Array.from(cat(z)).join(',')+']⟩')
  const lean = ['namespace DecisionGov.Fixture', ...defs, 'end DecisionGov.Fixture', ''].join('\n')
  const file = path.resolve(__dirname, '../DecisionGov/Fixture.lean')
  assert.equal(fs.readFileSync(file,'utf8').replaceAll('\r\n','\n'),lean)
  console.log('PASS  web3.js addresses, account order, signer flags and 15 Lean byte fixtures')
}
