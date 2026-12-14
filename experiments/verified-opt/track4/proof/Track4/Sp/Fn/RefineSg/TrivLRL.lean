import Track4.Sp.Fn.RefineSg.TrivLRK

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the split bookkeeping (900-971)

`tl_906g`: 906 -> 954 when the cell splits. `tl_900g`: `TLQ` at 900 -> `TLH` of
`fixRes level first v2 (v2 + h) w` at 954.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The bookkeeping as the machine does it, in its order. -/
theorem tl_fix_eq {n : Nat} (level first v2 h : Nat) (w : RefineSt n) (hf : first < v2)
    (hh : 0 < h) :
    fixRes level first v2 (v2 + h) w =
      let w1 : RefineSt n := { w with numcells := w.numcells + 1 }
      let w2 : RefineSt n := { w1 with cellstart := tlst1 w1 first v2 }
      let w3 : RefineSt n := { w2 with cellstart := tlst2 w2 v2 h }
      if (decide (v2 - first ≤ h) && !w.active.mem first) = true then
        (tlw5 level first v2 h w3).push first
      else (tlw5 level first v2 h w3).push v2 := by
  have hc : (v2 != v2 + h && v2 != first) = true := by
    simp only [bne_iff_ne, ne_eq, Bool.and_eq_true]; omega
  rw [fixRes_true _ _ _ _ _ hc]
  simp only [Nat.add_sub_cancel_left]
  rfl

section
variable [WellFormedLayout refineSgProg]

/-- **906-971**: the split's bookkeeping. -/
theorem tl_906g (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hS : TLQ t P L q w first v2 h V s)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h - 1))
    (hlb : ∀ i < P.n, w.lab[i]! < P.n) (hcs : w.cellstart.size = P.n) (hps : w.ptn.size = P.n)
    (hfv : first < v2) (hvh : v2 + h ≤ P.n) (hh : 0 < h) (hq : w.queue.size < P.n) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 954 1555) ∧
        ∃ V', TLH t P L q (fixRes P.level first v2 (v2 + h) w) V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 906⟩ := by
  have hn1 := hF.nm.nlt
  rw [tl_fix_eq P.level first v2 h w hfv hh]
  refine eventually_trans _ _ _ _ (tl_906 t P L q w first v2 h V s hF hS hcx) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hS1, hcx1⟩
  simp only at hpc1; subst hpc1
  refine eventually_trans _ _ _ _ (tl_908 t P L q _ first v2 h _ s1 hF hS1 hcx1 (by omega)
    (hlb first (by omega)) hcs (by omega)) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, V2, hS2, hcx2⟩
  simp only at hpc2; subst hpc2
  have hcs2 : (tlst1 { w with numcells := w.numcells + 1 } first v2).size = P.n := by
    unfold tlst1; split <;> simp [hcs]
  refine eventually_trans _ _ _ _ (tl_915 t P L q _ first v2 h _ s2 hF hS2 hcx2 (by omega)
    (hlb v2 (by omega)) hcs2 hh hvh) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, V3, hS3⟩
  simp only at hpc3; subst hpc3
  refine eventually_trans _ _ _ _ (tl_922 t P L q _ first v2 h _ s3 hF hS3 hfv (by omega) hps) ?_
  rintro ⟨s4, pc4⟩ ⟨hpc4, V4, hS4, hcx4, hsi4⟩
  simp only at hpc4; subst hpc4
  refine eventually_trans _ _ _ _ (tl_932 t P L q _ first v2 h _ s4 hF hS4 hcx4 hsi4 hq hfv hvh) ?_
  rintro ⟨s5, pc5⟩ (⟨hpc5, hle, hU⟩ | ⟨hpc5, hle, hU⟩)
  · simp only at hpc5; subst hpc5
    refine eventually_trans _ _ _ _ (tl_939 t P L q _ first v2 _ s5 hF hU (by omega)) ?_
    rintro ⟨s6, pc6⟩ ⟨hU6, (⟨hpc6, hmem⟩ | ⟨hpc6, hmem, hsi6, hcx6, hdi6⟩)⟩
    · simp only at hpc6; subst hpc6
      have hmem' : w.active.mem first = true := hmem
      have hc : (decide (v2 - first ≤ h) && !w.active.mem first) = false := by
        simp only [hmem', Bool.not_true, Bool.and_false]
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact tl_961 t P L q _ first v2 _ s6 hF hU6 (by omega) hq
    · simp only at hpc6; subst hpc6
      have hmem' : w.active.mem first = false := hmem
      have hc : (decide (v2 - first ≤ h) && !w.active.mem first) = true := by
        simp only [hmem', Bool.not_false, Bool.and_true, decide_eq_true_eq]; exact hle
      simp only [hc, ↓reduceIte]
      exact tl_950 t P L q _ first v2 _ s6 hF hU6 (by omega) hq hsi6 hcx6 hdi6
  · simp only at hpc5; subst hpc5
    have hc : (decide (v2 - first ≤ h) && !w.active.mem first) = false := by
      simp only [decide_eq_false hle, Bool.false_and]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact tl_961 t P L q _ first v2 _ s5 hF hU (by omega) hq

/-- **900-971**: `TLQ` -> `TLH` of the bookkeeping. -/
theorem tl_900g (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hS : TLQ t P L q w first v2 h V s)
    (hlb : ∀ i < P.n, w.lab[i]! < P.n) (hcs : w.cellstart.size = P.n) (hps : w.ptn.size = P.n)
    (hfv : first ≤ v2) (hvh : v2 + h ≤ P.n) (hh : 0 < h)
    (hqf : (fixRes P.level first v2 (v2 + h) w).queue.size ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 954 1555) ∧
        ∃ V', TLH t P L q (fixRes P.level first v2 (v2 + h) w) V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 900⟩ := by
  have hn1 := hF.nm.nlt
  refine tl_900 s v2 h hS.rdx hS.r8 (by omega) fun a ha => ?_
  refine tl_901 _ (v2 + h) ha (by omega) (by omega) fun c hc => ?_
  have hS' : TLQ t P L q w first v2 h V
      { s with regs := { { s with regs := { s.regs with rax := a } }.regs with rcx := c } } :=
    hS.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  refine eventually_trans _ _ _ _ (tl_902 t P L q w first v2 h V _ hF hS' ha hc hh (by omega)
    (by omega)) ?_
  rintro ⟨s1, pc1⟩ (⟨hpc1, V1, hH⟩ | ⟨hpc1, hne, hS1, hcx1⟩)
  · exact .done _ ⟨hpc1, V1, hH⟩
  · simp only at hpc1; subst hpc1
    have hc' : (v2 != v2 + h && v2 != first) = true := by
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true]; omega
    rw [tl_fixRes_qsize _ _ _ _ _ hc'] at hqf
    exact tl_906g t P L q w first v2 h V s1 hF hS1 hcx1 hlb hcs hps (by omega) hvh hh (by omega)

end

end Track4.Sp.Fn.RefineSg
