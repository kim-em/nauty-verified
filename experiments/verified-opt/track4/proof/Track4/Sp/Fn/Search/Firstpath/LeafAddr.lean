import Track4.Sp.Fn.Search.Firstpath.LeafView

/-! # `firstpathnode0`'s leaf path: the instruction addresses its RIP-relative accesses use -/

namespace Track4.Sp.Search.Firstpath

open Track4.Sparse

section
attribute [local instance] chunk020_layout

theorem c20a385 : chunk020.toExecutable.addrOf 385 = 0x4035e7 := by decide +kernel
theorem c20a386 : chunk020.toExecutable.addrOf 386 = 0x4035ee := by decide +kernel
theorem c20a388 : chunk020.toExecutable.addrOf 388 = 0x4035fa := by decide +kernel
theorem c20a390 : chunk020.toExecutable.addrOf 390 = 0x403606 := by decide +kernel
theorem c20a391 : chunk020.toExecutable.addrOf 391 = 0x40360c := by decide +kernel
theorem c20a393 : chunk020.toExecutable.addrOf 393 = 0x403616 := by decide +kernel
theorem c20a395 : chunk020.toExecutable.addrOf 395 = 0x403623 := by decide +kernel
theorem c20a399 : chunk020.toExecutable.addrOf 399 = 0x40363b := by decide +kernel
theorem c20a442 : chunk020.toExecutable.addrOf 442 = 0x4036d6 := by decide +kernel
theorem c20a443 : chunk020.toExecutable.addrOf 443 = 0x4036dc := by decide +kernel
theorem c20a444 : chunk020.toExecutable.addrOf 444 = 0x4036e2 := by decide +kernel
theorem c20a446 : chunk020.toExecutable.addrOf 446 = 0x4036eb := by decide +kernel
theorem c20a447 : chunk020.toExecutable.addrOf 447 = 0x4036f5 := by decide +kernel
theorem c20a449 : chunk020.toExecutable.addrOf 449 = 0x403702 := by decide +kernel
theorem c20a484 : chunk020.toExecutable.addrOf 484 = 0x403785 := by decide +kernel
theorem c20a543 : chunk020.toExecutable.addrOf 543 = 0x403853 := by decide +kernel
theorem c20a567 : chunk020.toExecutable.addrOf 567 = 0x4038a9 := by decide +kernel

end

end Track4.Sp.Search.Firstpath
