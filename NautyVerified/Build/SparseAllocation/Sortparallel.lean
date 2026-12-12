import NautyVerified.Build.SparseAllocation.Sortweights
import NautyVerified.Build.Snapshot.Sparse.NautilSortparallel

namespace NautyVerified.Build.SparseAllocations.sortparallel

export sortweights (rtl types allocated regalloc_eq validator_accepts transf_eq)

kernel_rfl rtl_eq : sparseSnap.global.«nautil:sortparallel» = .Gfun (.Internal rtl)
attribute [sparse_allocation] rtl_eq

end NautyVerified.Build.SparseAllocations.sortparallel
