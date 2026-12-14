import Track4.Sp.Fn.RefineSg.DistCLoop
import Track4.Sp.Fn.RefineSg.DistCRunC
import Track4.Sp.Fn.RefineSg.DistLoop

/-!
# `CellSeg` from `InstSeg` and `TailSeg`

The first run (`fr_run`, 238 → 226 | 291), the insertion loop (`mn_loop`, 291 → 1292), the
install (`InstSeg`, 1292 → 226 | 1371) and the tail (`TailSeg`, 1371 → 226), glued in the process
along `cell_split` and `finish_split`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt splitCounts DistanceState)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep install2 startsLit startsLit_eq tail finish_split)

theorem foldl_set_size (lab : Array Nat) (v2 : Nat) :
    ∀ (l : List Nat) (a : Array Nat), (l.foldl (fun a k => a.set! lab[k]! v2) a).size = a.size
  | [], _ => rfl
  | k :: l, a => by
    rw [List.foldl_cons, foldl_set_size lab v2 l]
    simp

theorem startsLit_size (lab starts : Array Nat) (v2 v3 : Nat) :
    (startsLit lab starts v2 v3).size = starts.size := by
  rw [startsLit_eq, foldl_set_size]

theorem install2_cs_size {n : Nat} (level first : Nat) (s : RefineSt n) (v2 v3 : Nat) :
    (install2 level first s v2 v3).cellstart.size = s.cellstart.size := by
  unfold install2
  dsimp only
  split <;> split <;> simp [startsLit_size]

theorem queue_get_lt {n level : Nat} {s : RefineSt n} (h : s.Valid level) :
    ∀ i < s.queue.size, s.queue[i]! < n := by
  intro i hi
  rw [getElem!_pos s.queue i hi]
  exact h.queue.set.bound (Array.getElem_mem_toList hi)

/-- **`CellSeg`** from the install and the tail. -/
theorem cellSeg_of (hI : InstSeg) (hT : TailSeg) : CellSeg := by
  intro hSI t P s0 s first V m os Q hF hC hds hv0 hd0 k
  have hfn := hC.lt
  have hc := hds.cell hfn
  have hlt' := dl_cell hds hfn hC.pf
  have hcell := hc.1
  have hl : s.cellend[first]! + 1 ≤ P.n := by omega
  have hin : ∀ q, first ≤ q → q + 1 < s.cellend[first]! + 1 → P.level < s.ptn[q]! :=
    fun q h1 h2 => hcell.2.2.1 q h1 (by omega)
  have hend : s.ptn[s.cellend[first]! + 1 - 1]! ≤ P.level := by
    have := hcell.2.2.2
    rwa [show first + (s.cellend[first]! + 1 - first) - 1 = s.cellend[first]! + 1 - 1 by omega]
      at this
  have hlab : ∀ q < P.n, s.lab[q]! < P.n := fun q hq =>
    Hex.GraphIso.Nauty.Sparse.perm_bound hds.valid.lab hq
  have hsz : s.lab.size = P.n := by simpa using hds.valid.lab.length_eq
  have hhits : ∀ v < P.n, s.hits[v]! ≤ P.n := fun v hv => by rw [hds.hits]; exact hd0 v hv
  have hvs := (hds.counts hv0 hd0 hfn).valid
  have hqs := dist_qle hvs
  refine pro_lift (xfer (FROut t P s first (s.cellend[first]! + 1)) 238 (by omega) m
    fun {_} _ => fr_run t P s first _ V m hF hC hl (by omega) hin hend hlab hhits)
    hC.dm.at_.mach.rom ?_
  rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc, hfr, hD, h13⟩ | ⟨hpc, u, hu, hfu, hul, hne, hH⟩⟩ hrom1
  · -- the whole cell is one run
    obtain rfl : pc1 = _ := hpc
    have e : splitCounts P.level first true s = s.hash first := by
      rw [cell_split P.level first _ s hfr]; simp
    exact k V1 m1 (by rw [e]; exact hD) h13
  · obtain rfl : pc1 = _ := hpc
    have hsplit : splitCounts P.level first true s =
        Hex.GraphIso.Nauty.Sparse.CountSort.finish P.level first (s.cellend[first]! + 1) true
          (mstate s first (mfold s first u (s.cellend[first]! + 1)).2.2.2.2)
          (mfold s first u (s.cellend[first]! + 1)).1 (mfold s first u (s.cellend[first]! + 1)).2.1
          (mfold s first u (s.cellend[first]! + 1)).2.2.1
          (mfold s first u (s.cellend[first]! + 1)).2.2.2.1 := by
      rw [cell_split P.level first u s hu]
      simp only [show (u == s.cellend[first]! + 1) = false from beq_false_of_ne (by omega),
        Bool.false_eq_true, ↓reduceIte]
    have hH' : MH t P s first u (mfold s first u u) V1 m1 := by rw [mfold_self]; exact hH
    have hInv := minv_fold s first u hfu hsz hlab hhits hne (s.cellend[first]! + 1 - u) (by omega)
    rw [show u + (s.cellend[first]! + 1 - u) = s.cellend[first]! + 1 by omega] at hInv
    refine pro_lift (xfer (fun A m' => m'.pc = A 1292 ∧ ∃ V',
        M1292 t P s first (s.cellend[first]! + 1) (mfold s first u (s.cellend[first]! + 1)) V' m'.data)
      291 (by omega) m1 fun {_} _ => mn_loop t P s first u _ hF hl hin hend hsz hlab hhits
        (by omega) hne _ u V1 m1 (Nat.le_refl _) (Nat.le_refl _) hul hH') hrom1 ?_
    rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hM⟩ hrom2
    obtain rfl : pc2 = _ := hpc2
    have haft := hInv.after (by omega)
    have hpre : InstPre P s first (s.cellend[first]! + 1) (mfold s first u (s.cellend[first]! + 1)) :=
      ⟨by have := hInv.fv2; omega, haft.2, hInv.v3j, hl, haft.1, hInv.size, hInv.labLt,
        hds.valid.scratch.starts_size, hds.valid.size, queue_get_lt hds.valid,
        by rw [← hsplit]; exact hqs⟩
    refine pro_lift (xfer (fun A m' => ∃ V',
        (m'.pc = A 226 ∧
          (s.cellend[first]! + 1 = (mfold s first u (s.cellend[first]! + 1)).2.1 ∨
            s.cellend[first]! + 1 = (mfold s first u (s.cellend[first]! + 1)).2.2.2.1) ∧
          DM t P (Hex.GraphIso.Nauty.Sparse.CountSort.finish P.level first (s.cellend[first]! + 1) true
            (mstate s first (mfold s first u (s.cellend[first]! + 1)).2.2.2.2)
            (mfold s first u (s.cellend[first]! + 1)).1 (mfold s first u (s.cellend[first]! + 1)).2.1
            (mfold s first u (s.cellend[first]! + 1)).2.2.1
            (mfold s first u (s.cellend[first]! + 1)).2.2.2.1) V' m'.data ∧
          m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.cellend[first]! + 1)) ∨
        (m'.pc = A 1371 ∧
          s.cellend[first]! + 1 ≠ (mfold s first u (s.cellend[first]! + 1)).2.1 ∧
          s.cellend[first]! + 1 ≠ (mfold s first u (s.cellend[first]! + 1)).2.2.2.1 ∧
          T1371 t P (install2 P.level first
            (((mstate s first (mfold s first u (s.cellend[first]! + 1)).2.2.2.2).hash
              (mfold s first u (s.cellend[first]! + 1)).2.2.1).hash
              (mfold s first u (s.cellend[first]! + 1)).2.1)
            (mfold s first u (s.cellend[first]! + 1)).2.1
            (mfold s first u (s.cellend[first]! + 1)).2.2.2.1)
            first (mfold s first u (s.cellend[first]! + 1)).2.1
            (mfold s first u (s.cellend[first]! + 1)).2.2.2.1 (s.cellend[first]! + 1) V' m'.data))
      1292 (by omega) m2 fun {_} hAd => hI t P s first _ _ V2 m2 hAd hF hM hpre) hrom2 ?_
    rintro ⟨m3, pc3⟩ ⟨V3, ⟨hpc3, -, hD3, h13⟩ | ⟨hpc3, hn2, hn3, hT3⟩⟩ hrom3
    · obtain rfl : pc3 = _ := hpc3
      exact k V3 m3 (by rw [hsplit]; exact hD3) h13
    · obtain rfl : pc3 = _ := hpc3
      have hfin := finish_split P.level first (s.cellend[first]! + 1) true
        (mstate s first (mfold s first u (s.cellend[first]! + 1)).2.2.2.2)
        (mfold s first u (s.cellend[first]! + 1)).1 (mfold s first u (s.cellend[first]! + 1)).2.1
        (mfold s first u (s.cellend[first]! + 1)).2.2.1
        (mfold s first u (s.cellend[first]! + 1)).2.2.2.1
      simp only [show (s.cellend[first]! + 1 == (mfold s first u (s.cellend[first]! + 1)).2.1) = false
        from beq_false_of_ne hn2, Bool.false_eq_true, ↓reduceIte] at hfin
      rw [← hsplit] at hfin
      have hpreT : TailPre P (install2 P.level first
            (((mstate s first (mfold s first u (s.cellend[first]! + 1)).2.2.2.2).hash
              (mfold s first u (s.cellend[first]! + 1)).2.2.1).hash
              (mfold s first u (s.cellend[first]! + 1)).2.1)
            (mfold s first u (s.cellend[first]! + 1)).2.1
            (mfold s first u (s.cellend[first]! + 1)).2.2.2.1)
          first (mfold s first u (s.cellend[first]! + 1)).2.1
          (mfold s first u (s.cellend[first]! + 1)).2.2.2.1 (s.cellend[first]! + 1) := by
        refine ⟨by have := hInv.fv2; omega, haft.2, by have := hInv.v3j; omega, hl, hInv.size,
          hInv.labLt, hds.valid.scratch.hits_size, hhits, ?_, ?_, fun i hi => queue_get_lt hds.valid i hi,
          by rw [← hfin]; exact hqs⟩
        · rw [install2_cs_size]; exact hds.valid.scratch.starts_size
        · show (s.ptn.set! _ _).size = P.n
          simp [hds.valid.size]
      exact hT hSI t P _ first _ _ _ V3 m3 os Q hF hT3 hpreT fun V4 m4 hD4 h14 =>
        k V4 m4 (by rw [hfin]; exact hD4) h14

end Track4.Sp.Fn.RefineSg
