import Track4.Fn.Search.Firstpath.LeafView

/-! # `firstpathnode0`'s leaf path: the instruction addresses its RIP-relative accesses use -/

namespace Track4.Search.Firstpath

open Track4.Dense

section
attribute [local instance] chunk020_layout

theorem c20a385 : chunk020.toExecutable.addrOf 385 = 0x403597 := by decide +kernel
theorem c20a386 : chunk020.toExecutable.addrOf 386 = 0x40359e := by decide +kernel
theorem c20a388 : chunk020.toExecutable.addrOf 388 = 0x4035aa := by decide +kernel
theorem c20a390 : chunk020.toExecutable.addrOf 390 = 0x4035b6 := by decide +kernel
theorem c20a391 : chunk020.toExecutable.addrOf 391 = 0x4035bc := by decide +kernel
theorem c20a393 : chunk020.toExecutable.addrOf 393 = 0x4035c6 := by decide +kernel
theorem c20a395 : chunk020.toExecutable.addrOf 395 = 0x4035d3 := by decide +kernel
theorem c20a399 : chunk020.toExecutable.addrOf 399 = 0x4035eb := by decide +kernel
theorem c20a442 : chunk020.toExecutable.addrOf 442 = 0x403686 := by decide +kernel
theorem c20a443 : chunk020.toExecutable.addrOf 443 = 0x40368c := by decide +kernel
theorem c20a444 : chunk020.toExecutable.addrOf 444 = 0x403692 := by decide +kernel
theorem c20a446 : chunk020.toExecutable.addrOf 446 = 0x40369b := by decide +kernel
theorem c20a447 : chunk020.toExecutable.addrOf 447 = 0x4036a5 := by decide +kernel
theorem c20a449 : chunk020.toExecutable.addrOf 449 = 0x4036b2 := by decide +kernel
theorem c20a484 : chunk020.toExecutable.addrOf 484 = 0x403735 := by decide +kernel
theorem c20a543 : chunk020.toExecutable.addrOf 543 = 0x403803 := by decide +kernel
theorem c20a567 : chunk020.toExecutable.addrOf 567 = 0x403859 := by decide +kernel

end

end Track4.Search.Firstpath
