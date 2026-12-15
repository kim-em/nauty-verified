import Track4.Sp.Fn.RefineSg.TrivZ

/-!
# TPMC glue: gcc's trivial pass from its intermediate points, as standalone theorems

The internal `k781` / `k775` of `RefineSg.segTrivial_of` (`TrivZ.lean`), and its stamp-1 overflow
branch, lifted out with the scratch `W` of the result a parameter (`segTrivial_of` takes
`W = V.w3`): `triv781` (781: the degree-0 exit, the scan, `sortints`, the cell loop),
`triv1165` (gcc's stamp-2 `memset` block, back to 781), `triv775` (the second stamp, or 1165),
`triv1180` (gcc's stamp-1 `memset` block, back to 775). TPMC's stamp overflows (`jg L40bc72` /
`jg L40bc33` of piece 084) land at 1180 / 1165. Kept out of `TrivZ.lean` so that the T3Triv
modules (importing it via `Segs.lean`) are not rebuilt.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
/-- **gcc's pass from 781** (after both stamps): the degree-0 exit, the scan, `sortints`, the
cell loop; to the `PassEnd` / `BotIn` continuations of `splitSingleton … (withScrX st W)`. -/
theorem triv781 (hCL : CellLoopOk) (hSI : SortintsSpec) {t : MachineData} {P : RP}
    {st : RefineSt P.n} {split : Nat} (W : Nat → Int) {os : OS} {Q : Proc → Prop}
    (hF : Fixed t P) (hsti : StI P st) (hq : split < P.n)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level) (hle : st.ptn[split]! ≤ P.level)
    (hPE : ∀ V' s', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩)
    (hBI : ∀ V' s', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 686⟩, os, none⟩) :
    ∀ V1 s1, T781 t P st split V1 s1 → RomInv sparseImage.romMem sparseBit 512 s1 →
      Eventually (Proc.step sparseImage) Q ⟨⟨s1, sA 781⟩, os, none⟩ := by
  intro V1 s1 hT hrom1
  letI : WellFormedLayout refineSgProg := sgLayout
  have hv := hsti.valid
  refine pro_lift (xfer (fun A m =>
      (m.pc = A 686 ∧ P.g.degree st.lab[split]! = 0 ∧
        ∃ V', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
      (m.pc = A 792 ∧ ∃ x, TB792 t P st split { V1 with fr := setF V1.fr .s08 x } m.data))
    781 (by omega) s1 fun {_} _ => tb_a t P st split V1 W s1 hF hv hT) hrom1 ?_
  rintro ⟨s2, pc2⟩ (⟨hpc, -, V2, hB⟩ | ⟨hpc, x, hB⟩) hrom2
  · obtain rfl : pc2 = _ := hpc
    exact hBI V2 s2 hB
  obtain rfl : pc2 = _ := hpc
  refine pro_lift (xfer (fun A m => m.pc = A 804 ∧
      ∃ x', TS t P st split { ({ V1 with fr := setF V1.fr .s08 x } : BV) with
        fr := setF (setF V1.fr .s08 x) .s30 x' } 0 m.data)
    792 (by omega) s2 fun {_} hAd => tb_b t P st split _ s2 hAd hF hv hB) hrom2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc, x', hS⟩ hrom3
  obtain rfl : pc3 = _ := hpc
  have hk0 : 0 < P.g.degree st.lab[split]! := hS.hk
  have hd : P.g.degree st.lab[split]! = 0 + (P.g.degree st.lab[split]! - 1) + 1 := by
    rw [Nat.zero_add, Nat.sub_add_cancel hk0]
  refine pro_lift (xfer (fun A m => m.pc = A 822 ∧ ∃ V', TE t P st split V' m.data)
    804 (by omega) s3 fun {_} _ => ts_loop t P st split hF hv hq _ 0 _ s3 hd hS) hrom3 ?_
  rintro ⟨s4, pc4⟩ ⟨hpc, V4, hE⟩ hrom4
  obtain rfl : pc4 = _ := hpc
  refine pro_lift (xfer (fun A m => m.pc = A 827 ∧ ∃ V', TF t P st split V' (tT P st split) m.data ∧
        m.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tT P st split).size)
    822 (by omega) s4 fun {_} _ => te_a t P st split V4 s4 hF hv hq hE) hrom4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc, V5, hT5, hrcx5⟩ hrom5
  obtain rfl : pc5 = _ := hpc
  have kCL : ∀ V6 s6, TF t P st split V6 (sortCells (tT P st split)) s6 →
      0 < (tT P st split).size → RomInv sparseImage.romMem sparseBit 512 s6 →
      Eventually (Proc.step sparseImage) Q ⟨⟨s6, sA 830⟩, os, none⟩ := fun V6 s6 hT6 hpos hrom6 =>
    hCL t P st split W V6 s6 os Q hF hsti hq hstart hle hpos hT6 hrom6 hPE
  refine pro_lift (xfer (fun A m =>
      (m.pc = A 683 ∧ (tT P st split).size = 0 ∧
        ∀ W, PassEnd t P (tInit P st split W) V5 m.data) ∨
      (m.pc = A 830 ∧ (tT P st split).size = 1 ∧
        TF t P st split V5 (sortCells (tT P st split)) m.data) ∨
      (m.pc = A 1140 ∧ 1 < (tT P st split).size ∧ TF t P st split V5 (tT P st split) m.data ∧
        m.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tT P st split).size))
    827 (by omega) s5 fun {_} _ => te_b t P st split V5 s5 hF hT5 hrcx5) hrom5 ?_
  rintro ⟨s6, pc6⟩ (⟨hpc, h0, hE⟩ | ⟨hpc, h1, hT6⟩ | ⟨hpc, h1, hT6, hrcx6⟩) hrom6
  · obtain rfl : pc6 = _ := hpc
    refine hPE V5 s6 ?_
    have e : splitSingleton P.g P.level split (withScrX st W) = tInit P st split W := by
      rw [te_ss]
      have : (sortCells (tT P st split)).toList = [] := by
        rw [Array.toList_eq_nil_iff, ← Array.size_eq_zero_iff, sortCells_size]; exact h0
      rw [this]; rfl
    rw [e]; exact hE W
  · obtain rfl : pc6 = _ := hpc
    exact kCL V5 s6 hT6 (by omega) hrom6
  · obtain rfl : pc6 = _ := hpc
    exact te_sort hSI hF hT6 h1 hrcx6 hrom6 fun V7 s7 hT7 =>
      kCL V7 s7 hT7 (by omega) hT7.at_.mach.rom

set_option maxHeartbeats 4000000 in
/-- **gcc's stamp-2 overflow block from 1165** (`memset`, back to 781), then `triv781`. -/
theorem triv1165 (hCL : CellLoopOk) (hSI : SortintsSpec) {t : MachineData} {P : RP}
    {st : RefineSt P.n} {split : Nat} (W : Nat → Int) {os : OS} {Q : Proc → Prop}
    (hF : Fixed t P) (hsti : StI P st) (hq : split < P.n)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level) (hle : st.ptn[split]! ≤ P.level)
    (hPE : ∀ V' s', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩)
    (hBI : ∀ V' s', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 686⟩, os, none⟩) :
    ∀ V1 s2, TrOv2 t P st split V1 s2 → RomInv sparseImage.romMem sparseBit 512 s2 →
      Eventually (Proc.step sparseImage) Q ⟨⟨s2, sA 1165⟩, os, none⟩ := by
  intro V1 s2 hO hrom2
  letI : WellFormedLayout refineSgProg := sgLayout
  refine pro_lift (xfer (fun A m => m.pc = A 1174 + -41734 ∧
      ∃ x, TrK2 t P st split V1 x (A 1174) m.data)
    1165 (by omega) s2 fun {_} hAd => ov2_call t P st split V1 s2 hAd hF hO) hrom2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc, x, hK⟩ hrom3
  obtain rfl : pc3 = _ := hpc
  rw [show ((fun j => sA (min j 1555)) 1174 + -41734 : Int64) = sparseMemset from tM1173]
  refine tr_ms2 hF hK hrom3 fun s4 hB hrom4 => ?_
  refine pro_lift (xfer (fun A m => m.pc = A 781 ∧
      T781 t P st split { V1 with st2 := 1, fr := setF V1.fr .s08 x, mk2 := fun _ => 0 } m.data)
    1174 (by omega) s4 fun {_} hAd => ov2_ret t P st split V1 x s4 hAd hB) hrom4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc, hT⟩ hrom5
  obtain rfl : pc5 = _ := hpc
  exact triv781 hCL hSI W hF hsti hq hstart hle hPE hBI _ _ hT hrom5

set_option maxHeartbeats 4000000 in
/-- **gcc's pass from 775** (after the first stamp): the second stamp or its overflow (1165),
then `triv781`. -/
theorem triv775 (hCL : CellLoopOk) (hSI : SortintsSpec) {t : MachineData} {P : RP}
    {st : RefineSt P.n} {split : Nat} (W : Nat → Int) {os : OS} {Q : Proc → Prop}
    (hF : Fixed t P) (hsti : StI P st) (hq : split < P.n)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level) (hle : st.ptn[split]! ≤ P.level)
    (hPE : ∀ V' s', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩)
    (hBI : ∀ V' s', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 686⟩, os, none⟩) :
    ∀ V1 s1, TrA t P st split V1 s1 → RomInv sparseImage.romMem sparseBit 512 s1 →
      Eventually (Proc.step sparseImage) Q ⟨⟨s1, sA 775⟩, os, none⟩ := by
  intro V1 s1 hA hrom1
  letI : WellFormedLayout refineSgProg := sgLayout
  refine pro_lift (xfer (fun A m =>
      (m.pc = A 781 ∧ T781 t P st split { V1 with st2 := V1.st2 + 1 } m.data) ∨
      (m.pc = A 1165 ∧ TrOv2 t P st split V1 m.data))
    775 (by omega) s1 fun {_} hAd => tr_b t P st split V1 s1 hAd hA) hrom1 ?_
  rintro ⟨s2, pc2⟩ (⟨hpc, hT⟩ | ⟨hpc, hO⟩) hrom2
  · obtain rfl : pc2 = _ := hpc
    exact triv781 hCL hSI W hF hsti hq hstart hle hPE hBI _ _ hT hrom2
  obtain rfl : pc2 = _ := hpc
  exact triv1165 hCL hSI W hF hsti hq hstart hle hPE hBI _ _ hO hrom2

set_option maxHeartbeats 4000000 in
/-- **gcc's stamp-1 overflow block from 1180** (`memset`, back to 775), then `triv775`. -/
theorem triv1180 (hCL : CellLoopOk) (hSI : SortintsSpec) {t : MachineData} {P : RP}
    {st : RefineSt P.n} {split : Nat} (W : Nat → Int) {os : OS} {Q : Proc → Prop}
    (hF : Fixed t P) (hsti : StI P st) (hq : split < P.n)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level) (hle : st.ptn[split]! ≤ P.level)
    (hPE : ∀ V' s', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩)
    (hBI : ∀ V' s', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 686⟩, os, none⟩) :
    ∀ V s1, TrOv1 t P st split V s1 → RomInv sparseImage.romMem sparseBit 512 s1 →
      Eventually (Proc.step sparseImage) Q ⟨⟨s1, sA 1180⟩, os, none⟩ := by
  intro V s1 hO hrom1
  letI : WellFormedLayout refineSgProg := sgLayout
  refine pro_lift (xfer (fun A m => m.pc = A 1189 + -41797 ∧
      ∃ x, TrK t P st split V x (A 1189) m.data)
    1180 (by omega) s1 fun {_} hAd => ov1_call t P st split V s1 hAd hF hO) hrom1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc, x, hK⟩ hrom2
  obtain rfl : pc2 = _ := hpc
  rw [show ((fun j => sA (min j 1555)) 1189 + -41797 : Int64) = sparseMemset from tM1188]
  refine tr_ms1 hF hK hrom2 fun s3 hB hrom3 => ?_
  refine pro_lift (xfer (fun A m => m.pc = A 775 ∧
      TrA t P st split { V with st1 := 1, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } m.data)
    1189 (by omega) s3 fun {_} hAd => ov1_ret t P st split V x s3 hAd hB) hrom3 ?_
  rintro ⟨s4, pc4⟩ ⟨hpc, hA⟩ hrom4
  obtain rfl : pc4 = _ := hpc
  exact triv775 hCL hSI W hF hsti hq hstart hle hPE hBI _ _ hA hrom4

end Track4.Sp.Fn.T3Triv
