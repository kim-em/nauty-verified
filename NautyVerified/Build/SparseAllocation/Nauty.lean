import NautyVerified.Build.SparseAllocationCertificate

namespace NautyVerified.Build.SparseAllocations

-- `certify_sparse_allocation nauty`, with a deeper recursion limit: on Lean
-- v4.38.0-rc2 the code generator needs more than the macro's 20000 here.
set_option Elab.async false in
set_option maxRecDepth 50000 in
certify_sparse_allocation nauty for nauty staged

end NautyVerified.Build.SparseAllocations
