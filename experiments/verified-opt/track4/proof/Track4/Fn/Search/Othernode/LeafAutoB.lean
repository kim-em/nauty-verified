import Track4.Dense.Chunks

/-! # `othernode0`: `chunk019` addresses of the automorphism leaves (rip-relative operands)

The `autoFirst` path (445 to 510, 667 to 687) and the `autoCanon` path (740 to 844).
-/

namespace Track4.Search.Othernode

open Track4.Dense

section C
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a446 : chunk019.toExecutable.addrOf 446 = 0x4028f4 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a447 : chunk019.toExecutable.addrOf 447 = 0x4028fb := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a461 : chunk019.toExecutable.addrOf 461 = 0x402922 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a462 : chunk019.toExecutable.addrOf 462 = 0x402928 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a463 : chunk019.toExecutable.addrOf 463 = 0x40292e := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a465 : chunk019.toExecutable.addrOf 465 = 0x40293b := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a470 : chunk019.toExecutable.addrOf 470 = 0x40294a := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a471 : chunk019.toExecutable.addrOf 471 = 0x402951 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a477 : chunk019.toExecutable.addrOf 477 = 0x402969 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a478 : chunk019.toExecutable.addrOf 478 = 0x402970 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a482 : chunk019.toExecutable.addrOf 482 = 0x40297f := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a486 : chunk019.toExecutable.addrOf 486 = 0x40298f := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a487 : chunk019.toExecutable.addrOf 487 = 0x402995 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a488 : chunk019.toExecutable.addrOf 488 = 0x40299c := by decide +kernel

end C

end Track4.Search.Othernode
