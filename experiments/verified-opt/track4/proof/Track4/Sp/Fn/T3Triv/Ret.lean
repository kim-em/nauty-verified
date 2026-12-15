import Track4.Sp.Fn.T3Triv.Head2

/-!
# TPMC: back from `sortints` (directives 276-279)

Reload `r11d = level` (slot `0x10`), `r10 = MASH` (slot `0x8`), `rcx = hitcells` (slot `0x38`) and
`r9 = HITCELL` (the static at `0x4343c8`): the cell loop's set-up `TSP` at 280.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem seg_sort_ret : SegSortRet := by
  intro _ t P st split V s hR
  have hm := hR.at_.mem
  have hrsp := hR.at_.mach.rsp
  obtain ⟨F10, h10⟩ := fr_load4 hm .s10 rfl
  have hl : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s10))) = BitVec.ofNat 32 P.level := by
    rw [hR.s10, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt]
  obtain ⟨F08, h08⟩ := fr_load hm .s08
  have e08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size) := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hR.s08
  obtain ⟨F38, h38⟩ := fr_load hm .s38
  have e38 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s38.width (V.fr .s38))) =
      BitVec.ofNat 64 (tT P st split).size := by
    rw [show RSF.s38.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hR.s38
  obtain ⟨F4, hF4⟩ := b_load hm .work4
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h08 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h38 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact at_eq hF4 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hl, e08, e38,
    nausparse_width, ofInt_ofBytes_toBytes 64 8 rfl]
  exact .done _ ⟨rfl, _, ⟨⟨hrsp, hR.at_.mach.df, hR.at_.mach.rom⟩, hR.at_.fr, hm⟩, hR.rep,
    ⟨hR.lab, hR.ptn, by
      show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 P.level)) = _
      exact Track4.Fn.RefineP.pk_sw3264 _⟩, hR.lc, hR.s40, rfl, rfl, rfl, hR.r13, hR.r14, hR.rbp,
    hR.sp, hR.mk2, hR.w4, by have := hR.pos; omega⟩

end Track4.Sp.Fn.T3Triv
