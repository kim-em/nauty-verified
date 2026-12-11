import NautyVerified.Build.SparseAllocation.RefineSg.RangeData
import NautyVerified.Build.SparseXTLCertificate

namespace NautyVerified.Build.RefineAllocation

open CompCert4Lean Allocator AllocationXTL

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

run_cmd
  SparseXTLCertificate.verify ⟨`emission, ← Lean.getCurrNamespace⟩ rtl types splitRanges splitInstructions
    (← `(rtl)) (← `(types)) (← `(splitRanges)) (← `(splitParams)) (← `(splitInstructions)) (← `(xtl))

theorem generated_xtl : emitBlocks config rtl types splitRanges splitParams splitInstructions = .ok xtl :=
  emission.correct

theorem xtl_of_ranges (h : splitLiveRanges rtl types = .ok (splitRanges, splitParams, splitInstructions)) :
    buildXTL config rtl types = .ok xtl :=
  build_of_ranges _ _ _ _ _ _ _ h generated_xtl

end NautyVerified.Build.RefineAllocation
