import Track4.Sparse.Chunks

/-! # `othernode0`: more `chunk019` addresses (rip-relative operands of the leaf paths) -/

namespace Track4.Sp.Search.Othernode

open Track4.Sparse

section C
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a120 : chunk019.toExecutable.addrOf 120 = 0x402424 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a121 : chunk019.toExecutable.addrOf 121 = 0x40242b := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a123 : chunk019.toExecutable.addrOf 123 = 0x40243b := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a124 : chunk019.toExecutable.addrOf 124 = 0x402442 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a658 : chunk019.toExecutable.addrOf 658 = 0x402cb3 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a659 : chunk019.toExecutable.addrOf 659 = 0x402cba := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a723 : chunk019.toExecutable.addrOf 723 = 0x402dbc := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a724 : chunk019.toExecutable.addrOf 724 = 0x402dc2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a725 : chunk019.toExecutable.addrOf 725 = 0x402dc9 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a726 : chunk019.toExecutable.addrOf 726 = 0x402dd0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a727 : chunk019.toExecutable.addrOf 727 = 0x402dd7 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a728 : chunk019.toExecutable.addrOf 728 = 0x402ddd := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a729 : chunk019.toExecutable.addrOf 729 = 0x402de4 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a732 : chunk019.toExecutable.addrOf 732 = 0x402df3 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a733 : chunk019.toExecutable.addrOf 733 = 0x402dfa := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a734 : chunk019.toExecutable.addrOf 734 = 0x402e01 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a735 : chunk019.toExecutable.addrOf 735 = 0x402e08 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a736 : chunk019.toExecutable.addrOf 736 = 0x402e0e := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a737 : chunk019.toExecutable.addrOf 737 = 0x402e14 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a741 : chunk019.toExecutable.addrOf 741 = 0x402e25 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a742 : chunk019.toExecutable.addrOf 742 = 0x402e2c := by decide +kernel

end C

end Track4.Sp.Search.Othernode
