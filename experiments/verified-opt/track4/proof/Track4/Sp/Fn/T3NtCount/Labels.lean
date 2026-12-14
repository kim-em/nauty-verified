import Track4.Sparse.Chunks
import Track4.Dense.LayoutShadow

/-!
# Pieces 060 and 080 in the whole sparse program

`chunk060_placed`, `chunk080_placed`: the open pieces 060 (`refine_sg`) and 080
(`t3s_ntcount`), placed by the whole layout, are their decoded directives at their starts
(`sparse_chunk_exe`, which holds for open pieces too). `sparse_label_L40dd80`,
`sparse_label_L40b25b`: the whole program's labels for the jumps between them (`refine_sg`'s
`jg` at piece-060 index 508 to piece 080's entry, and piece 080's exit `jmp` at index 45 back to
piece 060's index 509). This module does not import the slice's proofs.
-/

namespace Track4.Sp.Fn.T3NtCount
open Kraken (Layout WellFormedLayout)
open Track4.Dense
open Track4.Sparse

set_option maxRecDepth 100000

/-- Piece 080 placed by the whole layout is `chunk080_expected` at `0x40dd80`. -/
theorem chunk080_placed :
    (chunkWF sparseProgs sparseLayoutCat 80 (by decide)).toLayout.apply sparseProgs[80] =
      placedExe 0x40dd80 chunk080_expected :=
  (sparse_chunk_exe 80 (by decide) _ chunk080_start).trans
    (placed_eq_sized 0x40dd80 chunk080_expected chunk080_sizeOk).symm

/-- Piece 060 placed by the whole layout is `chunk060_expected` at `0x40aa40`. -/
theorem chunk060_placed :
    (chunkWF sparseProgs sparseLayoutCat 60 (by decide)).toLayout.apply sparseProgs[60] =
      placedExe 0x40aa40 chunk060_expected :=
  (sparse_chunk_exe 60 (by decide) _ chunk060_start).trans
    (placed_eq_sized 0x40aa40 chunk060_expected chunk060_sizeOk).symm

theorem chunk080_placed' :
    (@Kraken.Program.toExecutable _ _ sparseProgs[80]
      (chunkWF sparseProgs sparseLayoutCat 80 (by decide)).toLayout) =
      placedExe 0x40dd80 chunk080_expected := chunk080_placed

theorem chunk060_placed' :
    (@Kraken.Program.toExecutable _ _ sparseProgs[60]
      (chunkWF sparseProgs sparseLayoutCat 60 (by decide)).toLayout) =
      placedExe 0x40aa40 chunk060_expected := chunk060_placed

/-- The whole program resolves `L40dd80` (piece 080's entry) to `0x40dd80`. -/
theorem sparse_label_L40dd80 :
    (Kraken.Executable.labels sparseProg.toExecutable).label? "L40dd80" = some 0x40dd80 := by
  have h := chunk_label_addrOf sparseProgs sparseLayoutCat 80 (by decide) (lbl := "L40dd80")
    (m := 0) (by decide +kernel)
  rw [chunk080_placed'] at h
  exact h.trans (by decide +kernel)

/-- The whole program resolves `L40b25b` (piece 060's index 509) to `0x40b25b`. -/
theorem sparse_label_L40b25b :
    (Kraken.Executable.labels sparseProg.toExecutable).label? "L40b25b" = some 0x40b25b := by
  have h := chunk_label_addrOf sparseProgs sparseLayoutCat 60 (by decide) (lbl := "L40b25b")
    (m := 509) (by decide +kernel)
  rw [chunk060_placed'] at h
  exact h.trans (by decide +kernel)

end Track4.Sp.Fn.T3NtCount
