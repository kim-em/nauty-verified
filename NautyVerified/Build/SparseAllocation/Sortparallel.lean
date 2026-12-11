import NautyVerified.Build.SparseAllocation.Sortweights

namespace NautyVerified.Build.SparseAllocations.sortparallel

export sortweights (rtl types allocated regalloc_eq validator_accepts transf_eq)

kernel_rfl rtl_eq : sparseRTL.live.global.«nautil:sortparallel» = .Gfun (.Internal rtl)
attribute [sparse_allocation] rtl_eq

end NautyVerified.Build.SparseAllocations.sortparallel
