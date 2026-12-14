import Track4.Sp.Fn.RefineSg.NtHitB
import Track4.Sp.Fn.RefineSg.Callees

/-!
# `refine_sg`'s nontrivial pass, part 2c: the `sortints(HITCELL, hitcells)` call (1151)

`hb_split`: the body at the call as `Reserve 720 ⋆ HITCELL[0, k) ⋆ HR` (`HITCELL` split at `k`);
`nh_si`: `sortints`' contract (`SortintsSpec`) from `SK` to `SR` (`HITCELL[0, k)` = `ntT`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.Sp.Fn.SortStmt

set_option maxRecDepth 100000

/-- The body at the call but the stack and `HITCELL[0, k)`. -/
def HR (P : RP) (V : BV) (k : Nat) : Mem 64 → Prop :=
  CellsAt 4 (cellAddr 4 P.p4 k) (fun x => V.w4 (k + x)) (P.c4 - k) ⋆
    sepList (((items P V).eraseIdx 0).eraseIdx 10)

theorem hr_w4 (P : RP) (V : BV) (k : Nat) (w : Nat → Int) (hw : ∀ i, k ≤ i → w i = V.w4 i) :
    HR P { V with w4 := w } k = HR P V k := by
  have e : (fun x => w (k + x)) = (fun x => V.w4 (k + x)) := funext fun x => hw _ (by omega)
  unfold HR
  rw [show (fun x => ({ V with w4 := w } : BV).w4 (k + x)) = fun x => V.w4 (k + x) from e]
  simp only [items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

theorem hb_split (P : RP) (V : BV) (k : Nat) (X : Array Nat) (hX : X.size = k) (hk : k ≤ P.c4)
    (hw : ∀ i < k, V.w4 i = (X[i]! : Int)) :
    HB P V = Reserve 720 (P.r - 192#64) ⋆ (CellsAt 4 P.p4 (arrInt X) X.size ⋆ HR P V k) := by
  have e1 : rest P V 0 = CellsAt 4 P.p4 V.w4 P.c4 ⋆
      sepList (((items P V).eraseIdx 0).eraseIdx 10) :=
    sgSepList_focus _ 10 (by simp [items])
  have e3 : CellsAt 4 P.p4 V.w4 P.c4 = CellsAt 4 P.p4 V.w4 k ⋆
      CellsAt 4 (cellAddr 4 P.p4 k) (fun x => V.w4 (k + x)) (P.c4 - k) := by
    rw [← CellsAt.append]; congr 1; omega
  have e5 : CellsAt 4 P.p4 V.w4 k = CellsAt 4 P.p4 (arrInt X) X.size := by
    rw [hX]; exact CellsAt.congr fun i hi => hw i hi
  have e6 : Reserve 720 (P.r - 192#64) = Owned 720 (P.r - 912#64) := by
    rw [Reserve]; congr 1; bv_omega
  rw [HB, e1, e3, e5, e6, HR]
  ac_rfl

theorem sortints_bv : (Int64.ofInt t3sSortintsA).toBitVec = 0x40d9c0#64 := by decide

theorem tS1151 : sA 1152 + 7620 = Int64.ofInt t3sSortintsA :=
  sA_tgt (by omega) (by rw [calls_sgA.c1151, sortints_bv])

set_option maxHeartbeats 4000000 in
/-- **`sortints(HITCELL, hitcells)`** from 1151: back at `ret` with `HITCELL[0, k)` sorted. -/
theorem nh_si (hSI : SortintsSpec) {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat}
    {V0 V : BV} {ret : Int64} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hK : SK t P st split V0 V ret s) (hsti : StI P st) (hlt : split < P.n)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ V' s', SR t P st split V0 V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, Int64.ofInt t3sSortintsA⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := by rw [hF.r]; exact hF.al
  have hn := hF.nm.nlt
  have hb4 := hF.b4
  have hb4lo := hF.b4lo
  have hc4 : P.n ≤ P.c4 := hF.c4
  obtain ⟨hTn, hTl, -⟩ := nt_hb hF hK.hv hsti hlt hstart
  generalize hT : (ntC P st V0.w3 split).2.2 = T at hTn hTl
  have htc : ∀ i < T.size, V.w4 i = (T[i]! : Int) := by rw [← hT]; exact hK.touched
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
  have hZ : Z = Hex.GraphIso.Nauty.Sparse.sortCells T := by
    rw [Nat.zero_add, Array.extract_eq_self_of_le (by omega), Array.extract_eq_self_of_le (by omega)]
      at hZe
    exact hZe
  have hTs : (ntT P st V0.w3 split) = Z := by rw [hZ, ← hT]
  refine hk { V with w4 := fun i => if i < T.size then (Z[i]! : Int) else V.w4 i } s'
    ⟨⟨⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom'⟩, hK.fr, ?_⟩, hK.hv.w4 _, ?_,
      hK.pos, by rw [s15]; exact hK.lab, by rw [s12]; exact hK.ptn, by rw [s14]; exact hK.r14,
      by rw [sbx]; exact hK.rbx, hK.s10⟩
  · have hs2 := hb_split P { V with w4 := fun i => if i < T.size then (Z[i]! : Int) else V.w4 i }
      T.size Z hZs (by omega) (fun i hi => by simp only [if_pos hi])
    rw [hb_body_eq, hs2, hr_w4 P V T.size _ (fun i hi => by simp only [if_neg (by omega : ¬ i < T.size)]), hZs]
    rw [hK.rsp, show sortD = 720 from rfl] at hm'
    exact hm'
  · intro i hi
    rw [hTs] at hi ⊢
    have : i < T.size := by omega
    simp only [if_pos this]

end Track4.Sp.Fn.RefineSg
