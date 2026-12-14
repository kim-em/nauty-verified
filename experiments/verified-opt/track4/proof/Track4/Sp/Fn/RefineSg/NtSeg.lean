import Track4.Sp.Fn.RefineSg.NtFront

/-!
# `refine_sg`'s nontrivial pass: `SegNontrivial`

`segNontrivial_of`: the count phase (`nt_front`, 443 → 519 | 683) followed by the cell loop
(`SegNtCells`, 519 → 683). The `BotIn` continuation (686) is not used: the nontrivial pass always
ends at `L40b4fa` (683).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.SparseDispatch

/-- **`SegNontrivial`** from the cell loop's segment. -/
theorem segNontrivial_of (hC : SegNtCells SortindirectSpec) :
    SegNontrivial SortintsSpec SortindirectSpec := by
  intro hSI hSD t P st split V s os Q hF hP hnt hr9 r k683 _
  exact nt_front hSI hF hP hnt hr9 k683 fun V' s' hM =>
    hC hSD t P st split V.w3 V' s' os Q hF hM k683

end Track4.Sp.Fn.RefineSg
