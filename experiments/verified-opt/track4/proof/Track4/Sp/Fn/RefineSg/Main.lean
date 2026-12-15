import Track4.Sp.Fn.RefineSg.MainTop
import Track4.Sp.Fn.RefineSg.Pro
import Track4.Sp.Fn.RefineSg.Start
import Track4.Sp.Fn.RefineSg.PickW
import Track4.Sp.Fn.RefineSg.Bottom
import Track4.Sp.Fn.RefineSg.Finish
import Track4.Sp.Fn.RefineSg.Epi
import Track4.Sp.Fn.RefineSg.NtSeg
import Track4.Sp.Fn.RefineSg.NtLLoop
import Track4.Sp.Fn.RefineSg.NtLR5
import Track4.Sp.Fn.RefineSg.DistLoop
import Track4.Sp.Fn.RefineSg.DistCCell

/-!
# `refine_sg`'s contract from the proved segments and the open pieces

`refine_of_segs`: `refine_of` with the proved segments (`segPrologue`, `segStart`,
`segPickTP h963 h887` (the pick of iteration 7, trivial pass at `0x40deda`),
`segBottom`, `segFinish`, `segEpi`, `ntRunSeg`), the distance split `segDist_of hE (cellSeg_of hDI
hDT)` and the nontrivial pass `segNontrivial_of (segNtCells_of3 ntRunSeg hNI hNT)`; the
remaining hypotheses are the pieces still being proved.
-/

namespace Track4.Sp.Fn.RefineSg

open Track4.SparseDispatch

/-- **`refine_sg`'s contract** given the open pieces, as a function of its callees'
contracts. -/
theorem refine_of_segs (hTriv : SegTrivialAt SortintsSpec 0x40deda)
    (h963 : T3Triv.SegPick963W) (h887 : T3Triv.SegPick887W) (hNI : NtInsSeg) (hNT : NtTailSeg)
    (hE : EntrySeg) (hDI : InstSeg) (hDT : TailSeg) :
    DistvalsSpec → SortintsSpec → SortindirectSpec →
    ∀ {n : Nat} (G : Hex.SparseGraph n) sg L M pl pp level pnc pcnt pact pcode lab ptn active
      numcells snSz sn R ra,
      RefineSgC (Int64.ofInt refineSgA) G sg L M pl pp level pnc pcnt pact pcode lab ptn active
        numcells snSz sn R ra :=
  fun hdv hsi hsd =>
    refine_of segPrologue segStart (segDist_of hE (cellSeg_of hDI hDT)) (segPickTP h963 h887) hTriv
      (segNontrivial_of (segNtCells_of3 ntRunSeg hNI hNT)) segBottom segFinish segEpi hdv hsi hsd

end Track4.Sp.Fn.RefineSg
