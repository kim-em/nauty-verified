import Track4.Sp.Fn.T3Triv.Glue
import Track4.Sp.Fn.T3Triv.WLabels

/-!
# TPMC glue: `TPGlue` from the whole-program facts of `WLabels.lean`

The four exits of piece 084 (`tp_jg26`, `tp_jg31`, `tp_jmp213`, `tp_jmp216`, at literal
addresses) restated at `tpA` / `sA`; `tpGlue_of` takes the shadow transfer and `tpLayout`'s
executable.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64
open Track4.Sparse
open Track4.Sp.Fn.RefineSg (sA)
open Track4.Dense

theorem tpA_26 : tpA 26 = 0x40dee9 := by decide +kernel
theorem tpA_27 : tpA 27 = 0x40deef := by decide +kernel
theorem tpA_31 : tpA 31 = 0x40df08 := by decide +kernel
theorem tpA_32 : tpA 32 = 0x40df0e := by decide +kernel
theorem tpA_213 : tpA 395 = 0x40e437 := by decide +kernel
theorem tpA_216 : tpA 398 = 0x40e441 := by decide +kernel

theorem tpGlue_of
    (hsh : ∀ {post : MachineState → Prop} {init : MachineState},
      Eventually (step1 (placedExe 0x40de80 tpSized)) post init →
      Eventually (step1 sparseProg.toExecutable) post init)
    (hexe : (letI := tpLayout; tpProg.toExecutable) = placedExe 0x40de80 tpSized) : TPGlue where
  shadow := hsh
  exe := hexe
  j26 hseg htk hnt := tp_jg26 (by rw [← tpA_26]; exact hseg)
    (fun s hR hg => by rw [← sA_1180]; exact htk s hR hg)
    (fun s hR hg => by rw [← tpA_27]; exact hnt s hR hg)
  j31 hseg htk hnt := tp_jg31 (by rw [← tpA_31]; exact hseg)
    (fun s hR hg => by rw [← sA_1165]; exact htk s hR hg)
    (fun s hR hg => by rw [← tpA_32]; exact hnt s hR hg)
  j213 hrun hk := tp_jmp213 (by rw [← tpA_213]; exact hrun)
    (fun s hR => by rw [← sA_683]; exact hk s hR)
  j216 hrun hk := tp_jmp216 (by rw [← tpA_216]; exact hrun)
    (fun s hR => by rw [← sA_686]; exact hk s hR)

end Track4.Sp.Fn.T3Triv
