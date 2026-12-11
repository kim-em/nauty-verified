import NautyVerified.Build.SparseAllocation.RefineSg.GraphData
import NautyVerified.Build.SparseColorStart

namespace NautyVerified.Build.RefineAllocation

open CompCert4Lean.Allocator

certify_coloring_start cwLastInitial for finalXTL, lastGraph

abbrev cwLastLayout := cwLastInitial.layout
abbrev cwLastStart := cwLastInitial.start
theorem cw_last_start :
    initialColoring .empty finalXTL lastGraph = cwLastStart.toState cwLastLayout :=
  cwLastInitial.start_eq
theorem cw_last_valid : cwLastLayout.Valid finalXTL := cwLastInitial.valid

end NautyVerified.Build.RefineAllocation
