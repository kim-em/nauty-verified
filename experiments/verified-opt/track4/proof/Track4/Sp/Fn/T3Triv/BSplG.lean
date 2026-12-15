import Track4.Sp.Fn.T3Triv.BSplF

/-!
# TPMC half B: the split's bookkeeping composed (334-388)

`bq_152g` / `bq_160g`: the two singleton starts (gcc's `tlst1` / `tlst2`). `bq_install`: `TPQ`
at 334 -> `TPC` of `fixRes level first v2 (v2 + h) w` at `.Ltp_n` (388), in gcc's order
(`tl_fix_eq`).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

theorem bq_152g [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (w : RefineSt P.n) (first v2 h : Nat) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : TPQ t P st L w first v2 h V s) (hvn : v2 + h ≤ P.n)
    (hfv : first < v2) (hlb : ∀ i < P.n, w.lab[i]! < P.n) (hcs : w.cellstart.size = P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 342 ∧ ∃ V',
      TPQ t P st L { ({ w with numcells := w.numcells + 1 } : RefineSt P.n) with
        cellstart := tlst1 { w with numcells := w.numcells + 1 } first v2 } first v2 h V' m.data ∧
      m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r10 = s.regs.r10)
      ⟨s, tA 334⟩ := by
  have hn1 := hF.nm.nlt
  refine eventually_trans _ _ _ _ (bq_152 t P st L w first v2 h V s hF hS hvn (by omega)) ?_
  rintro ⟨s1, pc1⟩ ⟨V1, hS1, e1, e2, (⟨hpc, e⟩ | ⟨hpc, e⟩)⟩
  · simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (bq_157 t P st L _ first v2 h V1 s1 hF hS1 (by omega)
      (hlb first (by omega)) hcs) ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, V2, hS2, f1, f2⟩
    have ec : tlst1 { w with numcells := w.numcells + 1 } first v2 =
        w.cellstart.set! w.lab[first]! P.n := by simp [tlst1, e]
    rw [ec]
    exact .done _ ⟨hpc2, V2, hS2, f1.trans e1, f2.trans e2⟩
  · have ec : tlst1 { w with numcells := w.numcells + 1 } first v2 = w.cellstart := by
      simp [tlst1, e]
    rw [ec]
    exact .done _ ⟨hpc, V1, hS1, e1, e2⟩

theorem bq_160g [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (w : RefineSt P.n) (first v2 h : Nat) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : TPQ t P st L w first v2 h V s) (hvn : v2 + h ≤ P.n)
    (hh : 0 < h) (hlb : ∀ i < P.n, w.lab[i]! < P.n) (hcs : w.cellstart.size = P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 349 ∧ ∃ V',
      TPQ t P st L { w with cellstart := tlst2 w v2 h } first v2 h V' m.data ∧
      m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r10 = s.regs.r10)
      ⟨s, tA 342⟩ := by
  have hn1 := hF.nm.nlt
  refine eventually_trans _ _ _ _ (bq_160 t P st L w first v2 h V s hF hS hvn) ?_
  rintro ⟨s1, pc1⟩ ⟨V1, hS1, e1, e2, (⟨hpc, e⟩ | ⟨hpc, e⟩)⟩
  · simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (bq_164 t P st L _ first v2 h V1 s1 hF hS1 (by omega)
      (hlb v2 (by omega)) hcs) ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, V2, hS2, f1, f2⟩
    have ec : tlst2 w v2 h = w.cellstart.set! w.lab[v2]! P.n := by simp [tlst2, e]
    rw [ec]
    exact .done _ ⟨hpc2, V2, hS2, f1.trans e1, f2.trans e2⟩
  · have ec : tlst2 w v2 h = w.cellstart := by simp [tlst2, show h ≠ 1 by omega]
    rw [ec]
    exact .done _ ⟨hpc, V1, hS1, e1, e2⟩

/-- **334-388**: `TPQ` -> `TPC` of the bookkeeping at `.Ltp_n`. -/
theorem bq_install [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (w : RefineSt P.n) (first v2 h : Nat) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : TPQ t P st L w first v2 h V s)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 w.longcode) (hlc : w.longcode < 32768)
    (hlb : ∀ i < P.n, w.lab[i]! < P.n) (hcs : w.cellstart.size = P.n) (hps : w.ptn.size = P.n)
    (hfv : first < v2) (hvh : v2 + h ≤ P.n) (hh : 0 < h) (hq : w.queue.size < P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 388 ∧ ∃ V',
      TPC t P st L (fixRes P.level first v2 (v2 + h) w) V' m.data ∧
      m.data.regs.rbx = s.regs.rbx ∧
      m.data.regs.r10.toBitVec = BitVec.ofNat 64 (fixRes P.level first v2 (v2 + h) w).longcode)
      ⟨s, tA 334⟩ := by
  have hn1 := hF.nm.nlt
  rw [tl_fix_eq P.level first v2 h w hfv hh]
  refine eventually_trans _ _ _ _ (bq_152g t P st L w first v2 h V s hF hS hvh hfv hlb hcs) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, V1, hS1, e1, e2⟩
  simp only at hpc1; subst hpc1
  have hcs2 : (tlst1 { w with numcells := w.numcells + 1 } first v2).size = P.n := by
    unfold tlst1; split <;> simp [hcs]
  refine eventually_trans _ _ _ _ (bq_160g t P st L _ first v2 h V1 s1 hF hS1 hvh hh hlb hcs2) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, V2, hS2, f1, f2⟩
  simp only at hpc2; subst hpc2
  refine eventually_trans _ _ _ _ (bq_167 t P st L _ first v2 h V2 s2 hF hS2
    (by rw [f2, e2]; exact h10) hlc hq hfv hvh hps) ?_
  rintro ⟨s3, pc3⟩ ⟨g1, g2, (⟨hpc3, hle, hU⟩ | ⟨hpc3, hle, hU⟩)⟩
  · simp only at hpc3; subst hpc3
    refine eventually_trans _ _ _ _ (bq_182 t P st L _ first v2 _ s3 hF hU (by omega) hq) ?_
    rintro ⟨s4, pc4⟩ (⟨hpc4, hmem, V4, hC4, k1, k2⟩ | ⟨hpc4, hmem, hU4, k1, k2⟩)
    · have hmem' : w.active.mem first = false := hmem
      have hc : (decide (v2 - first ≤ h) && !w.active.mem first) = true := by
        simp only [hmem', Bool.not_false, Bool.and_true, decide_eq_true_eq]; exact hle
      simp only [hc, ↓reduceIte]
      exact .done _ ⟨hpc4, V4, hC4, k1.trans (g1.trans (f1.trans e1)), by rw [k2]; exact g2⟩
    · simp only at hpc4; subst hpc4
      have hmem' : w.active.mem first = true := hmem
      have hc : (decide (v2 - first ≤ h) && !w.active.mem first) = false := by
        simp only [hmem', Bool.not_true, Bool.and_false]
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine eventually_trans _ _ _ _ (bq_195 t P st L _ first v2 _ s4 hF hU4 (by omega) hq) ?_
      rintro ⟨s5, pc5⟩ ⟨hpc5, V5, hC5, j1, j2⟩
      exact .done _ ⟨hpc5, V5, hC5, j1.trans (k1.trans (g1.trans (f1.trans e1))),
        by rw [j2, k2]; exact g2⟩
  · simp only at hpc3; subst hpc3
    have hc : (decide (v2 - first ≤ h) && !w.active.mem first) = false := by
      simp only [decide_eq_false hle, Bool.false_and]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine eventually_trans _ _ _ _ (bq_195 t P st L _ first v2 _ s3 hF hU (by omega) hq) ?_
    rintro ⟨s5, pc5⟩ ⟨hpc5, V5, hC5, j1, j2⟩
    exact .done _ ⟨hpc5, V5, hC5, j1.trans (g1.trans (f1.trans e1)), by rw [j2]; exact g2⟩

end Track4.Sp.Fn.T3Triv
