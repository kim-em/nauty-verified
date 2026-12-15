import Track4.Sp.Fn.Harness.Top
import Track4.Sp.Fn.T3NvRead.Spec
import Track4.Sp.Fn.T3NvWrite.Spec
import Track4.Sp.Fn.Calloc

/-!
# The sparse `main` (chunk 0): callee addresses

`c0_<callee><r>`: the `call` before directive `r` of chunk 0 (`r` is its return address's
index) lands on its callee's entry in `sparseProg`: `t3s_nv_read` (chunk 74, 0x40dac0), `t3s_nv_write` (chunk 76, 0x40dc00),
`nauty_zalloc` (chunk 17), `sparsenauty` (chunk 69). `c0_main`: chunk 0's entry is `sparseMain`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN

section Addr
attribute [local instance] chunk000_layout

set_option maxRecDepth 100000

theorem c0_main : chunk000.toExecutable.addrOf 0 = sparseMain := by
  rw [sparseMain]; exact chunk000_addrOf' 0 (by decide)

theorem c0_read8 : chunk000.toExecutable.addrOf 8 + 51882 = Int64.ofInt 0x40dac0 := by
  decide

theorem c0_z20 : chunk000.toExecutable.addrOf 20 + 4136 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

theorem c0_z23 : chunk000.toExecutable.addrOf 23 + 4125 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

theorem c0_z26 : chunk000.toExecutable.addrOf 26 + 4114 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

theorem c0_z30 : chunk000.toExecutable.addrOf 30 + 4100 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

theorem c0_read39 : chunk000.toExecutable.addrOf 39 + 51755 = Int64.ofInt 0x40dac0 := by
  decide

theorem c0_z62 : chunk000.toExecutable.addrOf 62 + 3927 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

theorem c0_z65 : chunk000.toExecutable.addrOf 65 + 3912 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

theorem c0_read74 : chunk000.toExecutable.addrOf 74 + 51574 = Int64.ofInt 0x40dac0 := by
  decide

theorem c0_z89 : chunk000.toExecutable.addrOf 89 + 3813 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

theorem c0_read95 : chunk000.toExecutable.addrOf 95 + 51486 = Int64.ofInt 0x40dac0 := by
  decide

/-- The edge loop's call (`L401198`, idx 94) targets `t3s_nv_read_e` (0x40eb80). -/
theorem c0_reade95 : chunk000.toExecutable.addrOf 95 + 55774 = Int64.ofInt 0x40eb80 := by
  decide

theorem c0_sn159 : chunk000.toExecutable.addrOf 159 + 49913 = sparseSparsenauty := by
  rw [sparseSparsenauty, ← chunk069_addrOf' 0 (by decide)]; decide

theorem c0_w161 : chunk000.toExecutable.addrOf 161 + 51567 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w170 : chunk000.toExecutable.addrOf 170 + 51540 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w174 : chunk000.toExecutable.addrOf 174 + 51525 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w182 : chunk000.toExecutable.addrOf 182 + 51492 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w187 : chunk000.toExecutable.addrOf 187 + 51475 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w192 : chunk000.toExecutable.addrOf 192 + 51455 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w207 : chunk000.toExecutable.addrOf 207 + 51388 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w216 : chunk000.toExecutable.addrOf 216 + 51354 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w218 : chunk000.toExecutable.addrOf 218 + 51341 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w220 : chunk000.toExecutable.addrOf 220 + 51328 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w222 : chunk000.toExecutable.addrOf 222 + 51315 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w224 : chunk000.toExecutable.addrOf 224 + 51302 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w226 : chunk000.toExecutable.addrOf 226 + 51289 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w228 : chunk000.toExecutable.addrOf 228 + 51276 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w230 : chunk000.toExecutable.addrOf 230 + 51263 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w232 : chunk000.toExecutable.addrOf 232 + 51250 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_w245 : chunk000.toExecutable.addrOf 245 + 51221 = Int64.ofInt 0x40dc00 := by
  decide

theorem c0_z249 : chunk000.toExecutable.addrOf 249 + 3193 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

end Addr

end Track4.Sp.Fn.Harness.Main
