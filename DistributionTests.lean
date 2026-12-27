import DecisionGov.Distribution

/-! Executable boundary cases for the pure Genesis distribution. -/
set_option autoImplicit false

namespace DecisionGov.DistributionTests
open Distribution

private def plan : Plan := [⟨21, 500⟩, ⟨7, 300⟩, ⟨14, 200⟩]
private def start := Distribution.seal 1000 plan 40 60
private def one := start.bind (fun s => claim s 7 40)
private def two := one.bind (fun s => claimTo s 14 14 59)
private def complete := two.bind (fun s => claim s 21 59)
private def expired := two.bind (fun s => expire s 60)

#guard valid 1000 plan
#guard !valid 1001 plan
#guard !valid 999 plan
#guard !valid 0 []
#guard !valid 1 []
#guard !valid 0 [⟨1, 0⟩]
#guard !valid 1 [⟨0, 1⟩]
#guard !valid 1 [⟨2^256, 1⟩]
#guard !valid 1 [⟨1, 1⟩, ⟨2, 0⟩]
#guard !valid 3 [⟨8, 1⟩, ⟨5, 1⟩, ⟨8, 1⟩]
#guard !valid (2^64) [⟨1, 2^64⟩]
#guard !valid 1 [⟨1, 2^64 - 1⟩, ⟨2, 2⟩]
#guard valid (2^64 - 1) [⟨2^256 - 1, 2^64 - 1⟩]
#guard valid 10000 ((List.range 10000).map fun i => ⟨10000 - i, 1⟩)
#guard !valid 10001 ((List.range 10001).map fun i => ⟨i + 1, 1⟩)
#guard windowEnd 40 20 == 60
#guard windowEnd (2^64 - 3) 10 == 2^64 - 1
#guard (Distribution.seal 1001 plan 40 60).isNone
#guard (Distribution.seal 1000 plan 40 40).isNone
#guard (Distribution.seal 1000 plan 41 40).isNone
#guard (Distribution.seal 1000 plan 40 (2^64)).isNone

#guard start.isSome
#guard (start.bind fun s => claim s 7 39).isNone
#guard (start.bind fun s => claim s 42 41).isNone
#guard (start.bind fun s => claimTo s 7 21 45).isNone
#guard (start.bind fun s => claim s 7 60).isNone
#guard (start.bind fun s => expire s 59).isNone
#guard (one.map fun s => (s.claimed, due 7 s.remaining, total s.remaining)) == some (300, 0, 700)
#guard (one.bind fun s => claim s 7 45).isNone
#guard (two.bind fun s => claim s 7 59).isNone
#guard (two.map fun s => (s.plan, s.claimed, s.remaining)) == some (plan, 500, [⟨21, 500⟩])
#guard (expired.map fun s => (s.closed, s.claimed, s.burned, total s.remaining)) ==
  some (true, 500, 500, 0)
#guard (expired.bind fun s => expire s 61).isNone
#guard (expired.bind fun s => claim s 21 59).isNone
#guard ((start.bind fun s => expire s 60).map State.burned) == some 1000
#guard ((complete.bind fun s => expire s 60).map fun s => (s.claimed, s.burned)) == some (1000, 0)

end DecisionGov.DistributionTests
