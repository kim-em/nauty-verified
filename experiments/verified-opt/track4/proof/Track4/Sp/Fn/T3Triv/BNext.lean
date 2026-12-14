import Track4.Sp.Fn.T3Triv.BPure

/-!
# TPMC half B: the cell loop's bottom (directives 206-213)

`seg_cell_next` (`SegCellNext`): `rbx += 4`; `rbx != rsi` -> the next cell head (105), else
`.Ltp_out` (210-212: slot `0x08 := r10`, `rax = r10`) and the trap of `jmp 0x40b4fa` (213) in
`PassEnd` of `tlu |L| = splitSingleton …`.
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
theorem seg_cell_next : SegCellNext := by
  intro _ t P st split V W q s hPF hN
  have hC := hN.c
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i vb sb vt fl
  have hLn := bL_size P st split hPF.sti.valid hPF.lt
  have hn1 := hPF.fixed.nm.nlt
  have hq := hN.hq
  have hvb : vb = P.p4 + BitVec.ofNat 64 (4 * q) := by
    simp (config := { zetaDelta := true }) only [vb, Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [BitVec.add_comm]; exact hN.rbx
  have hvt : vt = P.p4 + BitVec.ofNat 64 (4 * q) -
      (P.p4 + BitVec.ofNat 64 (4 * (tlL P st split).size)) := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [BitVec.add_comm, hN.rbx, hC.rsi]
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [fl, bb_z4 _ (show q < 2 ^ 60 by omega)
    (show (tlL P st split).size < 2 ^ 60 by omega)]
  by_cases hlt : q = (tlL P st split).size
  · simp only [decide_eq_true hlt]
    have hm := hC.at_.mem
    have hab := hC.at_.mach.rom.2
    have hrsp := hC.at_.mach.rsp
    obtain ⟨F08, hF08⟩ := fr_load hm .s08
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF08 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 8 _ = dm1
    obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
    clear hX
    sym =>
    kstep 1
    tactic =>
    have hfull := tlu_full P st split W
    rw [← hlt] at hfull
    rw [← hfull]
    refine .done _ (Or.inr ⟨rfl, hlt, _, ⟨⟨hrsp, hC.at_.mach.df, ⟨hC.at_.mach.rom.1, hab1⟩⟩,
      frOk_set hC.at_.fr (by decide) _, hm1⟩, rep_fr hC.rep .s08 (by decide) _,
      ⟨hC.regs.lab, hC.regs.ptn, hC.regs.level⟩, ?_, ?_⟩)
    · dsimp only; rw [setF_self, BitVec.ofInt_toInt]; exact hN.r10
    · exact hN.r10
  · simp only [decide_eq_false hlt]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.not_false, ↓reduceIte]
    have hq' : q < (tlL P st split).size := Nat.lt_of_le_of_ne hq hlt
    exact .done _ (Or.inl ⟨rfl, V, hC.mv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      by rw [BitVec.add_comm]; exact hN.rbx, hN.r10, hq'⟩)

end Track4.Sp.Fn.T3Triv
