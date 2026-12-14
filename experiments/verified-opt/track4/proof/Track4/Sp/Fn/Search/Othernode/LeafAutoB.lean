import Track4.Sparse.Chunks

/-! # `othernode0`: `chunk019` addresses of the automorphism leaves (rip-relative operands)

The `autoFirst` path (445 to 510, 667 to 687) and the `autoCanon` path (740 to 844).
-/

namespace Track4.Sp.Search.Othernode

open Track4.Sparse

section C
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a446 : chunk019.toExecutable.addrOf 446 = 0x402944 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a447 : chunk019.toExecutable.addrOf 447 = 0x40294b := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a461 : chunk019.toExecutable.addrOf 461 = 0x402972 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a462 : chunk019.toExecutable.addrOf 462 = 0x402978 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a463 : chunk019.toExecutable.addrOf 463 = 0x40297e := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a465 : chunk019.toExecutable.addrOf 465 = 0x40298b := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a470 : chunk019.toExecutable.addrOf 470 = 0x40299a := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a471 : chunk019.toExecutable.addrOf 471 = 0x4029a1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a477 : chunk019.toExecutable.addrOf 477 = 0x4029b9 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a478 : chunk019.toExecutable.addrOf 478 = 0x4029c0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a482 : chunk019.toExecutable.addrOf 482 = 0x4029cf := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a486 : chunk019.toExecutable.addrOf 486 = 0x4029df := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a487 : chunk019.toExecutable.addrOf 487 = 0x4029e5 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a488 : chunk019.toExecutable.addrOf 488 = 0x4029ec := by decide +kernel

end C

end Track4.Sp.Search.Othernode
