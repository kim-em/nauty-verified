import Track4.Sparse.Chunks

/-!
# `othernode0`: addresses of `chunk019` directives

The address of directive `k` of `chunk019` (its own layout), for the RIP-relative operands
(`addrOf (k+1)` of an instruction at `k`) and the return addresses of the code from index 47 on.
Kept in a module of their own: each `decide +kernel` takes up to about 40 s.
-/

namespace Track4.Sp.Search.Othernode

open Track4.Sparse

section
attribute [local instance] chunk019_layout

theorem c19a57 : chunk019.toExecutable.addrOf 57 = 0x402336 := by decide +kernel
theorem c19a63 : chunk019.toExecutable.addrOf 63 = 0x40234b := by decide +kernel
theorem c19a67 : chunk019.toExecutable.addrOf 67 = 0x402359 := by decide +kernel
theorem c19a69 : chunk019.toExecutable.addrOf 69 = 0x402365 := by decide +kernel
theorem c19a72 : chunk019.toExecutable.addrOf 72 = 0x402370 := by decide +kernel
theorem c19a78 : chunk019.toExecutable.addrOf 78 = 0x402380 := by decide +kernel
theorem c19a85 : chunk019.toExecutable.addrOf 85 = 0x4023a0 := by decide +kernel
theorem c19a236 : chunk019.toExecutable.addrOf 236 = 0x402607 := by decide +kernel
theorem c19a514 : chunk019.toExecutable.addrOf 514 = 0x402a5f := by decide +kernel
theorem c19a518 : chunk019.toExecutable.addrOf 518 = 0x402a72 := by decide +kernel
theorem c19a538 : chunk019.toExecutable.addrOf 538 = 0x402acd := by decide +kernel
theorem c19a542 : chunk019.toExecutable.addrOf 542 = 0x402adb := by decide +kernel
theorem c19a547 : chunk019.toExecutable.addrOf 547 = 0x402aee := by decide +kernel
theorem c19a551 : chunk019.toExecutable.addrOf 551 = 0x402afb := by decide +kernel
theorem c19a552 : chunk019.toExecutable.addrOf 552 = 0x402b01 := by decide +kernel
theorem c19a555 : chunk019.toExecutable.addrOf 555 = 0x402b0a := by decide +kernel
theorem c19a561 : chunk019.toExecutable.addrOf 561 = 0x402b21 := by decide +kernel
theorem c19a565 : chunk019.toExecutable.addrOf 565 = 0x402b30 := by decide +kernel
theorem c19a595 : chunk019.toExecutable.addrOf 595 = 0x402bab := by decide +kernel
theorem c19a600 : chunk019.toExecutable.addrOf 600 = 0x402bc5 := by decide +kernel
theorem c19a605 : chunk019.toExecutable.addrOf 605 = 0x402bd4 := by decide +kernel
theorem c19a609 : chunk019.toExecutable.addrOf 609 = 0x402be2 := by decide +kernel
theorem c19a615 : chunk019.toExecutable.addrOf 615 = 0x402bf8 := by decide +kernel
theorem c19a618 : chunk019.toExecutable.addrOf 618 = 0x402c03 := by decide +kernel
theorem c19a620 : chunk019.toExecutable.addrOf 620 = 0x402c0c := by decide +kernel
theorem c19a624 : chunk019.toExecutable.addrOf 624 = 0x402c1c := by decide +kernel
theorem c19a626 : chunk019.toExecutable.addrOf 626 = 0x402c23 := by decide +kernel
theorem c19a632 : chunk019.toExecutable.addrOf 632 = 0x402c3a := by decide +kernel
theorem c19a633 : chunk019.toExecutable.addrOf 633 = 0x402c41 := by decide +kernel
theorem c19a641 : chunk019.toExecutable.addrOf 641 = 0x402c66 := by decide +kernel
theorem c19a645 : chunk019.toExecutable.addrOf 645 = 0x402c77 := by decide +kernel
theorem c19a648 : chunk019.toExecutable.addrOf 648 = 0x402c83 := by decide +kernel
theorem c19a654 : chunk019.toExecutable.addrOf 654 = 0x402ca1 := by decide +kernel
theorem c19a655 : chunk019.toExecutable.addrOf 655 = 0x402ca7 := by decide +kernel

end

end Track4.Sp.Search.Othernode
