import NautyVerified.Build.SparseAllocation.RefineSg.GraphData
import NautyVerified.Build.SparseColorStart

namespace NautyVerified.Build.RefineAllocation

open CompCert4Lean.Allocator

certify_coloring_start cwFirstInitial for trimmed, firstGraph

abbrev cwFirstLayout := cwFirstInitial.layout
abbrev cwFirstStart := cwFirstInitial.start
theorem cw_first_start :
    initialColoring .empty trimmed firstGraph = cwFirstStart.toState cwFirstLayout :=
  cwFirstInitial.start_eq
theorem cw_first_valid : cwFirstLayout.Valid trimmed := cwFirstInitial.valid

end NautyVerified.Build.RefineAllocation
