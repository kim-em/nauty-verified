import Track4.Dense.Chunks

/-! # `othernode0`: `chunk019` addresses of the automorphism leaves (rip-relative operands)

The `autoFirst` path (445 to 510, 667 to 687) and the `autoCanon` path (740 to 844).
-/

namespace Track4.Search.Othernode

open Track4.Dense

section C
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a489 : chunk019.toExecutable.addrOf 489 = 0x4029a3 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a491 : chunk019.toExecutable.addrOf 491 = 0x4029af := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a493 : chunk019.toExecutable.addrOf 493 = 0x4029ba := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a500 : chunk019.toExecutable.addrOf 500 = 0x4029d2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a501 : chunk019.toExecutable.addrOf 501 = 0x4029d9 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a502 : chunk019.toExecutable.addrOf 502 = 0x4029e0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a503 : chunk019.toExecutable.addrOf 503 = 0x4029e7 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a506 : chunk019.toExecutable.addrOf 506 = 0x4029f1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a510 : chunk019.toExecutable.addrOf 510 = 0x402a00 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a669 : chunk019.toExecutable.addrOf 669 = 0x402c8e := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a670 : chunk019.toExecutable.addrOf 670 = 0x402c95 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a671 : chunk019.toExecutable.addrOf 671 = 0x402c9b := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a674 : chunk019.toExecutable.addrOf 674 = 0x402ca6 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a675 : chunk019.toExecutable.addrOf 675 = 0x402cad := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a676 : chunk019.toExecutable.addrOf 676 = 0x402cb4 := by decide +kernel

end C

end Track4.Search.Othernode
