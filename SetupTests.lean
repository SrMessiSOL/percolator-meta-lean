import DecisionGov.Setup

set_option autoImplicit false
namespace DecisionGov.SetupTests
open Setup

private def bytes (a : Array UInt8) : ByteArray := ⟨a⟩
private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def key (b : UInt8) : ByteArray := ⟨Array.replicate 32 b⟩
private def payer := key 1
private def mint := key 2
private def authority := key 3
private def destination := key 4
private def recipient := key 5

#guard rawSupply 1 0 == some 1
#guard rawSupply 42_000_000 0 == some 42_000_000
#guard defaultRawSupply == some 42_000_000_000_000
#guard rawSupply 0xffffffffffffffff 0 == some 0xffffffffffffffff
#guard rawSupply 1 19 == some 10_000_000_000_000_000_000
#guard (rawSupply 2 19).isNone
#guard rawSupply 0 19 == some 0
#guard (rawSupply 0 20).isNone
#guard (rawSupply 1 255).isNone
#guard rawSupply 18_446_744_073_709 6 == some 18_446_744_073_709_000_000
#guard (rawSupply 18_446_744_073_710 6).isNone

private def standard := defaultInitCoinIxs payer mint authority destination recipient
private def custom := initFixedSupplyCoinIxs payer mint authority destination recipient
private def rent : AccountMeta := ⟨rentSysvar, false, false⟩
private def mintW : AccountMeta := ⟨mint, false, true⟩
private def destW : AccountMeta := ⟨destination, false, true⟩
private def auth : AccountMeta := ⟨authority, true, false⟩

-- Independent wire vectors for System CreateAccount and classic SPL Token.
-- Rent minimums from the SDK defaults are 1,461,600 and 2,039,280 lamports.
private def createMint : Instruction :=
  ⟨systemProgram, #[⟨payer,true,true⟩, ⟨mint,true,true⟩],
   bytes #[0,0,0,0,96,77,22,0,0,0,0,0,82,0,0,0,0,0,0,0] ++ tokenProgram⟩
private def createDestination : Instruction :=
  ⟨systemProgram, #[⟨payer,true,true⟩, ⟨destination,true,true⟩],
   bytes #[0,0,0,0,240,29,31,0,0,0,0,0,165,0,0,0,0,0,0,0] ++ tokenProgram⟩
private def expected (decimals : UInt8) (mintTo : ByteArray) : Array Instruction :=
  #[createMint,
    ⟨tokenProgram, #[mintW, rent], bytes #[0,decimals] ++ authority ++ bytes #[0]⟩,
    createDestination,
    ⟨tokenProgram, #[destW, ⟨mint,false,false⟩, ⟨recipient,false,false⟩, rent], bytes #[1]⟩,
    ⟨tokenProgram, #[mintW, destW, auth], mintTo⟩,
    ⟨tokenProgram, #[mintW, auth], bytes #[6,0,0]⟩]

#guard standard == some (expected 6 (bytes #[7,0,160,20,227,50,38,0,0]))
#guard standard == custom 6 42_000_000
#guard custom 2 3 == some (expected 2 (bytes #[7,44,1,0,0,0,0,0,0]))
#guard custom 0 0 == some (expected 0 (bytes #[7,0,0,0,0,0,0,0,0]))
#guard custom 0 0xffffffffffffffff == some (expected 0 (bytes #[7,255,255,255,255,255,255,255,255]))
#guard (custom 20 0).isNone && (custom 19 2).isNone
#guard (defaultInitCoinIxs (zeros 31) mint authority destination recipient).isNone
#guard (defaultInitCoinIxs payer mint authority destination (zeros 33)).isNone

open TWAP
private def dao := key 31
private def engine := key 32
private def multisig (collector : Bool) :=
  let head := bytes #[224,116,121,186,68,161,79,236] ++ key 33 ++ dao ++
    bytes #[1,0,128,58,9,0] ++ zeros 16
  let option := if collector then bytes #[1] ++ key 34 else bytes #[0]
  head ++ option ++ bytes #[252,1,0,0,0] ++ dao ++ bytes #[7]

private def change (source : ByteArray) (i : Nat) (value : ByteArray) :=
  source.extract 0 i ++ value ++ source.extract (i+value.size) source.size

private def ms := multisig false
private def rented := multisig true
private def control (data : ByteArray) := validateMetadaoSquadsControl data dao
private def initOk (data : ByteArray) := initAuthorityGate squadsProgram data dao engine

#guard minTimelockSecs == 604800
#guard ms.size == 133 && rented.size == 165
#guard control ms && control rented && initOk ms && initOk rented
#guard initOk (ms ++ zeros 32)
#guard (List.range ms.size).all (fun len => !(control (ms.extract 0 len)))
#guard (List.range rented.size).all (fun len => !(control (rented.extract 0 len)))
#guard !(control (change ms 0 (bytes #[0])))
#guard !(control (change ms 72 (bytes #[0,0])))
#guard !(control (change ms 72 (bytes #[1,1])))
#guard !(control (change ms 94 (bytes #[2])))
#guard !(control (change rented 94 (bytes #[0])))
#guard !(control (change ms 96 (bytes #[0,0,0,0])))
#guard !(control (change rented 128 (bytes #[1,0,0,1])))
#guard !(control (change ms 100 (key 99)))
#guard !(control (change rented 132 (key 99)))
#guard (List.range 256).all fun mask =>
  control (change ms 132 (bytes #[mask.toUInt8])) == (mask == 7)

-- A two-member Futarchy multisig may serve other consumers. The original
-- TWAP program specifically asks for one all-permissions member.
private def twoMembers := ms.extract 0 96 ++ bytes #[2,0,0,0] ++ dao ++ bytes #[6] ++ key 35 ++ bytes #[5]
#guard !(control twoMembers)
#guard !(control (change ms 96 (bytes #[2,0,0,0]) ++ key 35 ++ bytes #[7]))

-- Authority and lock are checked by process_init_config outside the member parser.
private def wrongAuthority := change ms 40 (key 99)
private def short := change ms 74 (bytes #[127,58,9,0])
#guard control wrongAuthority && !(initOk wrongAuthority)
#guard control short && !(initOk short)
#guard initOk (change ms 74 (bytes #[129,58,9,0]))
#guard initOk (change rented 74 (bytes #[255,255,255,255]))
#guard !(initAuthorityGate (key 9) ms dao engine)
#guard !(initAuthorityGate squadsProgram ms dao (zeros 32))
#guard !(initAuthorityGate squadsProgram ms dao (zeros 31))
private def zeroDao := change (change ms 40 (zeros 32)) 100 (zeros 32)
#guard validateMetadaoSquadsControl zeroDao (zeros 32)
#guard !(initAuthorityGate squadsProgram zeroDao (zeros 32) engine)

end DecisionGov.SetupTests
