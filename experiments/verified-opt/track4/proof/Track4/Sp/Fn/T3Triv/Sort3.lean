import Track4.Sp.Fn.T3Triv.Head2

/-!
# TPMC: `sortints(HITCELL, hitcells)` in the process (as `te_si`)

From `TK3` at `t3s_sortints` back at `ret` with `TR3`: `HITCELL[0, hitcells)` sorted, the rest of
the body and the callee-saved registers kept.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.RefineSg

set_option maxHeartbeats 4000000 in
theorem seg_sort3 : SegSort3 SortintsSpec := by
  intro hSI t P st split V ret s os Q hF hK hrom hk
  have hal : P.r.toNat % 16 = 8 := by rw [hF.r]; exact hF.al
  have hn := hF.nm.nlt
  have hb4 := hF.b4
  have hb4lo := hF.b4lo
  have hc4 : P.n ≤ P.c4 := hF.c4
  generalize hT : tT P st split = T at hK
  have hTn : T.size ≤ P.n := by rw [← hT]; exact hK.sp.size_le
  have hTl : ∀ i < T.size, T[i]! < P.n := by
    intro i hi
    rw [← hT] at hi ⊢
    have hmem : (tT P st split)[i]! ∈ (tT P st split).toList := by
      rw [show (tT P st split)[i]! = (tT P st split)[i] from getElem!_pos (tT P st split) i hi]
      exact Array.getElem_mem_toList hi
    exact hK.sp.lt _ hmem
  have htc : ∀ i < T.size, V.w4 i = (T[i]! : Int) := by rw [← hT]; exact hK.w4
  have hsplit := hb_split P V T.size T rfl (by omega) htc
  have hcall : SysV.Call sortD (CellsAt 4 P.p4 (arrInt T) T.size ⋆ HR P V T.size) ret s := by
    refine ⟨?_, hK.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hK.rsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := P.r.isLt
      omega
    · rw [hK.rsp, show sortD = 720 from rfl, ← hsplit]; exact hK.mem
  have hp4 : ((P.p4.toNat : Nat) : Int) = P.b .work4 := by
    show ((BitVec.ofInt 64 (P.b .work4)).toNat : Int) = _
    rw [BitVec.toNat_ofInt]
    have : (P.b .work4) % (2 ^ 64 : Nat) = P.b .work4 := Int.emod_eq_of_lt hb4.1 (by omega)
    rw [this]; exact Int.toNat_of_nonneg hb4.1
  have hc : ((P.c4 : Nat) : Int) = P.b .work4Sz := by
    have := hF.szs .work4Sz (by decide) (by decide)
    exact Int.toNat_of_nonneg this.2
  have hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 T.size := by rw [← hT]; exact hK.rsi
  refine ProcSpec.call (ProcSpec.romInv (hSI P.p4 T 0 T.size (HR P V T.size) ret)
    Track4.Sp.Search.sparse_sparseBit_inRom)
    ⟨⟨hcall, by rw [hK.rdi]; exact (BitVec.add_zero _).symm, hrsi, by omega, by omega,
      fun i _ h2 => by have := hTl i (by omega); omega, by omega, by omega⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, Z, hZs, hZe, -, hrsp', hdf', hsv, hm'⟩, hrom'⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv
  have hZ : Z = sortCells T := by
    rw [Nat.zero_add, Array.extract_eq_self_of_le (by omega), Array.extract_eq_self_of_le (by omega)]
      at hZe
    exact hZe
  subst hT
  refine hk { V with w4 := w4S V Z (tT P st split).size } s'
    ⟨⟨⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom'⟩, hK.fr, ?_⟩, rep_w4 hK.rep _, hK.lc, hK.s08,
      hK.s38, hK.s10, hK.s40, hK.sp, hK.mk2, ?_, hK.pos, by rw [s15]; exact hK.lab,
      by rw [s12]; exact hK.ptn, by rw [s13]; exact hK.r13, by rw [s14]; exact hK.r14,
      by rw [sbp]; exact hK.rbp⟩
  · have hs2 := hb_split P { V with w4 := w4S V Z (tT P st split).size } (tT P st split).size Z hZs
      (by omega) (fun i hi => by simp only [w4S, if_pos hi])
    rw [hb_body_eq, hs2, hr_w4 P V (tT P st split).size _
      (fun i hi => by simp only [w4S, if_neg (by omega : ¬ i < (tT P st split).size)]), hZs]
    rw [hK.rsp, show sortD = 720 from rfl] at hm'
    exact hm'
  · intro i hi
    rw [← hZ] at hi ⊢
    have : i < (tT P st split).size := by omega
    simp only [w4S, if_pos this]

end Track4.Sp.Fn.T3Triv
