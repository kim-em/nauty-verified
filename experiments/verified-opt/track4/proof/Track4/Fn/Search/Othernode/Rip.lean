import Track4.Dense.Chunks

/-!
# `othernode0`: addresses of `chunk019` directives

The address of directive `k` of `chunk019` (its own layout), for the RIP-relative operands
(`addrOf (k+1)` of an instruction at `k`) and the return addresses of the code from index 47 on.
Kept in a module of their own: each `decide +kernel` takes up to about 40 s.
-/

namespace Track4.Search.Othernode

open Track4.Dense

section
attribute [local instance] chunk019_layout

theorem c19a57 : chunk019.toExecutable.addrOf 57 = 0x4022e6 := by decide +kernel
theorem c19a63 : chunk019.toExecutable.addrOf 63 = 0x4022fb := by decide +kernel
theorem c19a67 : chunk019.toExecutable.addrOf 67 = 0x402309 := by decide +kernel
theorem c19a69 : chunk019.toExecutable.addrOf 69 = 0x402315 := by decide +kernel
theorem c19a72 : chunk019.toExecutable.addrOf 72 = 0x402320 := by decide +kernel
theorem c19a78 : chunk019.toExecutable.addrOf 78 = 0x402330 := by decide +kernel
theorem c19a85 : chunk019.toExecutable.addrOf 85 = 0x402350 := by decide +kernel
theorem c19a236 : chunk019.toExecutable.addrOf 236 = 0x4025b7 := by decide +kernel
theorem c19a514 : chunk019.toExecutable.addrOf 514 = 0x402a0f := by decide +kernel
theorem c19a518 : chunk019.toExecutable.addrOf 518 = 0x402a22 := by decide +kernel
theorem c19a538 : chunk019.toExecutable.addrOf 538 = 0x402a7d := by decide +kernel
theorem c19a542 : chunk019.toExecutable.addrOf 542 = 0x402a8b := by decide +kernel
theorem c19a547 : chunk019.toExecutable.addrOf 547 = 0x402a9e := by decide +kernel
theorem c19a551 : chunk019.toExecutable.addrOf 551 = 0x402aab := by decide +kernel
theorem c19a552 : chunk019.toExecutable.addrOf 552 = 0x402ab1 := by decide +kernel
theorem c19a555 : chunk019.toExecutable.addrOf 555 = 0x402aba := by decide +kernel
theorem c19a561 : chunk019.toExecutable.addrOf 561 = 0x402ad1 := by decide +kernel
theorem c19a565 : chunk019.toExecutable.addrOf 565 = 0x402ae0 := by decide +kernel
theorem c19a595 : chunk019.toExecutable.addrOf 595 = 0x402b5b := by decide +kernel
theorem c19a600 : chunk019.toExecutable.addrOf 600 = 0x402b75 := by decide +kernel
theorem c19a605 : chunk019.toExecutable.addrOf 605 = 0x402b84 := by decide +kernel
theorem c19a609 : chunk019.toExecutable.addrOf 609 = 0x402b92 := by decide +kernel
theorem c19a615 : chunk019.toExecutable.addrOf 615 = 0x402ba8 := by decide +kernel
theorem c19a618 : chunk019.toExecutable.addrOf 618 = 0x402bb3 := by decide +kernel
theorem c19a620 : chunk019.toExecutable.addrOf 620 = 0x402bbc := by decide +kernel
theorem c19a624 : chunk019.toExecutable.addrOf 624 = 0x402bcc := by decide +kernel
theorem c19a626 : chunk019.toExecutable.addrOf 626 = 0x402bd3 := by decide +kernel
theorem c19a632 : chunk019.toExecutable.addrOf 632 = 0x402bea := by decide +kernel
theorem c19a633 : chunk019.toExecutable.addrOf 633 = 0x402bf1 := by decide +kernel
theorem c19a641 : chunk019.toExecutable.addrOf 641 = 0x402c16 := by decide +kernel
theorem c19a645 : chunk019.toExecutable.addrOf 645 = 0x402c27 := by decide +kernel
theorem c19a648 : chunk019.toExecutable.addrOf 648 = 0x402c33 := by decide +kernel
theorem c19a654 : chunk019.toExecutable.addrOf 654 = 0x402c51 := by decide +kernel
theorem c19a655 : chunk019.toExecutable.addrOf 655 = 0x402c57 := by decide +kernel

end

end Track4.Search.Othernode
