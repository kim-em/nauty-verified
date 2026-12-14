import Track4.Sp.Fn.Search.Firstpath.LeafJ

/-!
# `firstpathnode0`'s leaf path: the last stores and the hook tests (540 to 285)

`seg_lc`: `canoncode[level + 1] := 0x7fff`, `stats->canupdates := 1`; `userlevelproc` is `0`,
so the `je` at 547 is taken and the call `*%r10` at `0x40388a` is unreached; `usercanonproc`
is `0`, so the `je` at 567 to `L403400` is taken and the calls at `0x4038d8` (`dispatch+0x10`)
and `0x403922` (`usercanonproc`) are unreached; then `eax = level - 1`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section K
attribute [local instance] chunk020_layout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 540 to 285**: the last stores; `userlevelproc = 0` and `usercanonproc = 0` rule out
the calls at `0x40388a`, `0x4038d8` and `0x403922`. -/
theorem seg_lc (a : BitVec 64) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (B : NautyF → Int) (T : StatsF → Int) (lab fl cl fc cc tz : Nat → Int) (Y : Mem 64 → Prop)
    (level : Nat) (hl : level ≤ n) (hn : n < 2 ^ 30) (h1 : 1 ≤ level)
    (hBul : B .userlevelproc = 0) (hBuc : B .usercanonproc = 0)
    (hrsp : s.regs.rsp.toBitVec = a)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdi : s.regs.rdi.toBitVec = S.pCC) (hr8 : s.regs.r8.toBitVec = S.stats)
    (hv08 : b .v08 = ((2 * level : Nat) : Int))
    (hm : s.dmem =⋆ LV S n B T lab fl cl fc cc tz ((frameR a).At b ⋆ Y)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 285 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level - 1) ∧
      t.data.dmem =⋆ LV S n B (setF T .canupdates 1) lab fl cl fc (upd cc (level + 1) 32767) tz
        ((frameR a).At b ⋆ Y))
      ⟨s, chunk020.toExecutable.addrOf 540⟩ := by
  have hm' := hm
  rw [lv_out] at hm'
  obtain ⟨F1, h1f⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm' .v08⟩
  obtain ⟨F2, h2⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, nautyR.load hm .userlevelproc⟩
  have hmc := hm
  rw [lv_cc] at hmc
  obtain ⟨F3, h3⟩ := CellsAt.load hmc (i := level + 1) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h1f (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a543]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes FP.v08.width (b .v08))) =
      BitVec.ofNat 64 (2 * level) := by
    rw [show FP.v08.width = 8 from rfl, ofInt_bytes8, hv08, BitVec.ofInt_natCast]
  have hv2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .userlevelproc)
      (B .userlevelproc))) = 0#64 := by
    rw [show nautyR.width .userlevelproc = 8 from rfl, ofInt_bytes8, hBul]; rfl
  simp only [hv1, hv2]
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrdi]; laddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 2 _ = dm1
  have hm1 : dm1 =⋆ LV S n B T lab fl cl fc (upd cc (level + 1) 32767) tz ((frameR a).At b ⋆ Y) := by
    rw [← hA1, lv_cc]
    refine storeInt_val (v' := 32767) (by decide) ?_
    exact store_at (by simp (config := { zetaDelta := true }) only [cellAddr, hrdi]; laddr)
      (CellsAt.store hmc (by omega) _)
  clear hA1
  have hm1' := hm1
  rw [lv_stats] at hm1'
  obtain ⟨F4, h4⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, (statsR S.stats).load hm1' .canupdates⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h4 (by simp (config := { zetaDelta := true }) only [statsR, StatsF.off, hr8]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 : dm2 =⋆ LV S n B (setF T .canupdates 1) lab fl cl fc (upd cc (level + 1) 32767) tz
      ((frameR a).At b ⋆ Y) := by
    rw [← hA2, lv_stats]
    refine storeInt_val (v' := 1) (by decide) ?_
    exact store_at (by simp (config := { zetaDelta := true }) only [statsR, StatsF.off, hr8]; daddr)
      ((statsR S.stats).store hm1' .canupdates _)
  clear hA2
  obtain ⟨F5, h5⟩ : ∃ F, dm2 =⋆ _ ⋆ F := ⟨_, nautyR.load hm2 .usercanonproc⟩
  sym =>
  kstep 2
  tactic =>
  rename_i z _
  have hz : z = 0#64 := by
    simp (config := { zetaDelta := true }) only
  clear_value z; subst hz
  simp only [show (0#64 == BitVec.zero 64) = true by decide, ↓reduceIte]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a567]
    exact sep_at h5 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v _
  have hv : v = 0#64 := by
    simp (config := { zetaDelta := true }) only [hBuc]
    rw [show nautyR.width .usercanonproc = 8 from rfl, ofInt_bytes8]; rfl
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [show (0#64 == BitVec.zero 64) = true by decide, ite_True']
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero]
  rw [Track4.Sp.Fn.nvw_idx32 _ level 1 _ hrbx h1 (by omega) (by decide)]
  exact .done _ ⟨rfl, rfl, rfl, by simp, hm2⟩

end K

end Track4.Sp.Search.Firstpath
