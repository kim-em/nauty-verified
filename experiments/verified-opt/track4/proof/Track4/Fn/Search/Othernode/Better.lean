import Track4.Fn.Search.Othernode.PruneProc
import Track4.Fn.Search.Othernode.Canonproc
import Track4.Fn.Refine1.PlaceQuad

/-!
# `othernode0`: the better leaf's install (pure part and memory carving)

* `obetSt`, `leafExit_better`: `leafExit (.better sr)` is `pruneReturn` of `obetSt`, which is
  `install` after the `maxlevel` update.
* `OArrX`, `arrays_split`: `ArraysAt` with `lab`, `canonlab`, `canoncode` and `canong` split off.
* `oinst_carve`: the statics opened as `nautyR.At bs`, with `lab`, `canonlab` (cells only) and
  `canoncode` in front, and the way back to `NautyStatics` for the installed state.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv ofInt_ptr)

/-! ## Pure -/

/-- The better leaf's state before `pruneReturn`: `install` after the `maxlevel` update. -/
def obetSt {n : Nat} (level sr : Nat) (st : Search n) : Search n :=
  Hex.GraphIso.Nauty.install level sr
    (if level > st.maxlevel then { st with maxlevel := level } else st)

theorem leafExit_better {n : Nat} (level sr : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.leafExit (.better sr) level st =
      Hex.GraphIso.Nauty.pruneReturn level (obetSt level sr st) := by
  unfold Hex.GraphIso.Nauty.leafExit obetSt
  by_cases h : level > st.maxlevel
  · simp only [h, Id.run]; rw [if_pos (by first | rfl | simp [bne] | (revert sr; decide))]; rfl
  · simp [h, Id.run]; rfl

/-! ## `ArraysAt` with the install's arrays split off -/

section arr
variable {n : Nat}

/-- `ArraysAt` without `lab`, `canonlab`, `canoncode` and `canong`. -/
def OArrX (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) : Mem 64 → Prop :=
  CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
  SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
  (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
  ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆
  ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
  ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
  AutosAt S.ws S.M S.capD st.autos ⋆ GraphAt S.g S.M S.gw ctx.g

theorem arrays_split (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) :
    ArraysAt S ctx st =
      CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
        (ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
          ((Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n) ⋆
            CanongAt S.canong S.M st.canong st.samerows) ⋆ OArrX S ctx st))) := by
  unfold ArraysAt OArrX
  rw [show ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL =
    (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n))
    from rfl]
  ac_rfl

theorem canongAt_mono {c : BitVec 64} {M : Nat} {rows : Array (Hex.GraphIso.Nauty.VSet n)}
    {a b : Nat} (h : b ≤ a) {m : Mem 64} (hm : CanongAt c M rows a m) :
    CanongAt c M rows b m :=
  let ⟨cw, h1, h2⟩ := hm
  ⟨cw, fun v hv => h1 v (by omega), h2⟩

/-- The statics opened for the install: `nautyR.At`, then `lab`, the `canonlab` cells and
`canoncode`, and a frame `K`; and the way back for an installed state `st'`. -/
theorem oinst_carve {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {pre nsp : Bool}
    {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    ∃ fr K, (m =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
        (ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆ (K ⋆ R))))) ∧
    ∀ (st' : Search n) (fr' : NautyF → Int) (m' : Mem 64), SInv st' →
      st'.lab = st.lab → st'.canong = st.canong → st'.samerows ≤ st.samerows →
      OArrX S ctx st' = OArrX S ctx st → StatsAt S.stats st' pre = StatsAt S.stats st pre →
      (m' =⋆ nautyR.At (bssOf S n st' nsp (chainHead chain) fr') ⋆
        (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.pCL (arrInt st'.canonlab) n ⋆
          (ArrCap 2 S.pCC (arrInt st'.canoncode) (n + 2) S.capCC ⋆ (K ⋆ R))))) →
      m' =⋆ NautyStatics S ctx st' pre nsp chain ⋆ R := by
  obtain ⟨_, hok, fr, h'⟩ := NautyStatics.open h
  refine ⟨fr, ((Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n) ⋆
      CanongAt S.canong S.M st.canong st.samerows) ⋆
      (OArrX S ctx st ⋆ (StatsAt S.stats st pre ⋆ (WorkAt S ⋆ TcChainAt S.M chain)))), ?_, ?_⟩
  · refine fp_conv ?_ h'
    unfold NautyRest; rw [arrays_split]; ac_rfl
  · intro st' fr' m' hi hlab hcg hsr hx hsa hm'
    refine NautyStatics.close (fr := fr') hi hok ?_
    have hm2 : m' =⋆ CanongAt S.canong S.M st.canong st.samerows ⋆
        (nautyR.At (bssOf S n st' nsp (chainHead chain) fr') ⋆
          (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.pCL (arrInt st'.canonlab) n ⋆
            (ArrCap 2 S.pCC (arrInt st'.canoncode) (n + 2) S.capCC ⋆
              ((Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n) ⋆
                (OArrX S ctx st ⋆ (StatsAt S.stats st pre ⋆ (WorkAt S ⋆ TcChainAt S.M chain)))) ⋆
                R))))) :=
      fp_conv (by ac_rfl) hm'
    have hm3 := sep_mono (fun _ h => canongAt_mono hsr h) (fun _ h => h) hm2
    refine fp_conv ?_ hm3
    unfold NautyRest; rw [arrays_split, hx, hsa, hlab, hcg]; ac_rfl

end arr

end Track4.Search.Othernode
