import Track4.Sp.Fn.T3Triv.BBase

/-!
# TPMC half B: the cell loop's set-up (directives 280-285)

`seg_cell_setup` (`SegCellSetup`): `rbx = HITCELL`, `rsi = &HITCELL[hitcells]`, `r9 = HITS`
(absolute load of `work3`), the alignment `nop`s; to the first cell head (286) in `TPH 0`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
theorem seg_cell_setup : SegCellSetup := by
  intro _ t P st split V W s hPF hT
  have hm := hT.at_.mem
  have hab := hT.at_.mach.rom.2
  obtain ⟨F3, hF3⟩ := b_load hm .work3
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨rfl, V, ⟨⟨⟨⟨hT.at_.mach.rsp, hT.at_.mach.df, hT.at_.mach.rom⟩, hT.at_.fr,
    hT.at_.mem⟩, tInit_rep hT.rep split W, ⟨hT.regs.lab, hT.regs.ptn, hT.regs.level⟩, hT.s40, ?_, ?_,
    hT.r13, hT.r14, hT.rbp, hT.mk2, hT.w4⟩, ?_, ?_, ?_⟩⟩
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b .work3))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl]
  · show _ = _ + BitVec.ofNat 64 (4 * (sortCells (tT P st split)).size)
    dsimp only
    rw [sortCells_size, bb_lea4u, hT.r9, hT.rcx, bb_ofNat4]
  · show s.regs.r9.toBitVec = _
    rw [hT.r9]; simp
  · exact hT.r10
  · rw [sortCells_size]; exact hT.pos

end Track4.Sp.Fn.T3Triv
