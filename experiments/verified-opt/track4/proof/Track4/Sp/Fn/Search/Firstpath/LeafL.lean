import Track4.Sp.Fn.Search.Firstpath.LeafK
import Track4.Sp.Fn.Search.Firstpath.LeafPure

/-!
# `firstpathnode0`'s leaf path: index 383 to 285

* `seg_l398`: `rdx := firstlab` (398);
* `leaf_run`: from 383 to 285, `seg_la`, `seg_l398`, `f1_copy`, `seg_lb`, `f2_copy`, `cc_copy`,
  `seg_lc`: the statics, `statsblk` members and arrays become `firstterminal`'s (`ftB`, `ftT`,
  `ftFC`, `ftCC`), `eax = level - 1`.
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

section L
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 398**: `rdx := firstlab`. -/
theorem seg_l398 (s : MachineData) {n : Nat} (S : SLoc)
    (B : NautyF → Int) (T : StatsF → Int) (lab fl cl fc cc tz : Nat → Int) (Y : Mem 64 → Prop)
    (hBfl : B .firstlab = ptr S.pFL)
    (hm : s.dmem =⋆ LV S n B T lab fl cl fc cc tz Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 399 ∧ t.data.dmem = s.dmem ∧ t.data.df = s.df ∧
      t.data.regs.rdx.toBitVec = S.pFL ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.regs.r8 = s.regs.r8 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.regs.rsi = s.regs.rsi)
      ⟨s, chunk020.toExecutable.addrOf 398⟩ := by
  obtain ⟨F1, h1⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, nautyR.load hm .firstlab⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a399]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .firstlab) (B .firstlab))) =
      S.pFL := by
    rw [show nautyR.width .firstlab = 8 from rfl, hBfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **Index 383 to 285**: the leaf path's stores and copies, `eax = level - 1`. -/
theorem leaf_run (a : BitVec 64) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (B : NautyF → Int) (T : StatsF → Int) (lab fl cl fc cc tz : Nat → Int) (Y : Mem 64 → Prop)
    (level : Nat) (hl : level ≤ n) (hn : n < 2 ^ 30) (hn0 : 0 < n) (h1 : 1 ≤ level)
    (hBst : B .stats = ptr S.stats) (hBfc : B .firstcode = ptr S.pFC)
    (hBtc : B .firsttc = ptr S.pTC) (hBgc : B .getcanon = 1) (hBfl : B .firstlab = ptr S.pFL)
    (hBcl : B .canonlab = ptr S.pCL) (hBcc : B .canoncode = ptr S.pCC)
    (hBul : B .userlevelproc = 0) (hBuc : B .usercanonproc = 0)
    (hrsp : s.regs.rsp.toBitVec = a)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 level)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (4 * level))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hr13 : s.regs.r13.toBitVec = S.lab)
    (hv08 : b .v08 = ((2 * level : Nat) : Int))
    (hm : s.dmem =⋆ LV S n B T lab fl cl fc cc tz ((frameR a).At b ⋆ Y)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 285 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level - 1) ∧
      t.data.dmem =⋆ LV S n (ftB B level) (ftT T level) lab lab lab (ftFC fc level)
        (ftCC fc cc level) (upd tz (level + 1) (-1)) ((frameR a).At b ⋆ Y))
      ⟨s, chunk020.toExecutable.addrOf 383⟩ := by
  refine eventually_trans _ _ _ _ (seg_la a b s S B T lab fl cl fc cc tz Y level hl hn hn0 hBst
    hBfc hBtc hBgc hrsp hrbx hr12 hrcx hv08 hm) ?_
  rintro ⟨t1, pc1⟩ ⟨hpc, g_rsp, g_df, g_rbx, g_rbp, g_rcx, g_r12, g_r13, g_r14, g_r8, g_rsi,
    g_r15, hm1⟩
  simp only at hpc g_rsp g_df g_rbx g_rbp g_rcx g_r12 g_r13 g_r14 g_r8 g_rsi g_r15 hm1
  subst hpc
  refine eventually_trans _ _ _ _ (seg_l398 t1 S _ _ lab fl cl _ cc _ _
    (by simp [setF, hBfl]) hm1) ?_
  rintro ⟨t2, pc2⟩ ⟨hpc, d2, df2, rdx2, rbx2, rbp2, rcx2, rsp2, r82, r122, r132, r142, r152, rsi2⟩
  simp only at hpc d2 df2 rdx2 rbx2 rbp2 rcx2 rsp2 r82 r122 r132 r142 r152 rsi2
  subst hpc
  have hm2 := hm1
  rw [← d2, lv_cpFL] at hm2
  refine f1_copy S.lab S.pFL lab fl _ n (by omega) hn0 t2 (by rw [r132, g_r13]; exact hr13) rdx2
    hm2 (by rw [rcx2, g_rcx]; exact hrcx) _ fun t3 hF1 => ?_
  have hm3 := hF1.mem
  rw [← lv_cpFL] at hm3
  refine eventually_trans _ _ _ _ (seg_lb t3 S _ _ lab lab cl _ cc _ _ level (by omega)
    (by simp [setF, hBcl]) (by rw [hF1.lk.rbx, rbx2, g_rbx]; exact hrbx)
    (by rw [hF1.lk.r15, r152]; exact g_r15) hF1.r9 hm3) ?_
  rintro ⟨t4, pc4⟩ ⟨hpc, rsp4, df4, rbx4, rbp4, rcx4, r84, r124, r134, r144, r154, rsi4, rdi4,
    rdx4, hm4⟩
  simp only at hpc rsp4 df4 rbx4 rbp4 rcx4 r84 r124 r134 r144 r154 rsi4 rdi4 rdx4 hm4
  subst hpc
  rw [lv_cpCL] at hm4
  refine f2_copy S.lab S.pCL lab cl _ n (by omega) hn0 t4
    (by rw [r134, hF1.lk.r13, r132, g_r13]; exact hr13) rdi4 rdx4 t2.regs.r12.toBitVec
    (by rw [r124]; exact hF1.r12) hm4 (by rw [rcx4, hF1.lk.rcx, rcx2, g_rcx]; exact hrcx) _
    fun t5 hF2 => ?_
  have hm5 := hF2.mem
  rw [← lv_cpCL] at hm5
  refine cc_copy t5 S _ _ lab lab lab _ cc _ _ level hl hn (by simp [setF, hBcc])
    (by rw [hF2.lk.rbx, rbx4, hF1.lk.rbx, rbx2, g_rbx]; exact hrbx)
    (by rw [hF2.lk.rbp, rbp4, hF1.lk.rbp, rbp2, g_rbp]; exact hrbp)
    (by rw [hF2.rsi, rsi4, hF1.rsi, rsi2]; exact g_rsi) hm5 _ fun t6 hLK hrdi6 hm6 => ?_
  have e_rsp : t6.regs.rsp = s.regs.rsp := by
    rw [hLK.rsp, hF2.lk.rsp, rsp4, hF1.lk.rsp, rsp2, g_rsp]
  have e_df : t6.df = s.df := by
    rw [hLK.df, hF2.lk.df, df4, hF1.lk.df, df2, g_df]
  refine eventually_trans _ _ _ _ (seg_lc a b t6 S _ _ lab lab lab _ _ _ Y level hl hn h1
    (by simp [setF, hBul]) (by simp [setF, hBuc]) (by rw [e_rsp]; exact hrsp)
    (by rw [hLK.rbx, hF2.lk.rbx, rbx4, hF1.lk.rbx, rbx2, g_rbx]; exact hrbx) hrdi6
    (by rw [hLK.r8, hF2.lk.r8, r84, hF1.lk.r8, r82]; exact g_r8) hv08 hm6) ?_
  rintro ⟨t7, pc7⟩ ⟨hpc, rsp7, df7, rax7, hm7⟩
  exact .done _ ⟨hpc, by rw [rsp7, e_rsp], by rw [df7, e_df], rax7, hm7⟩

end L

end Track4.Sp.Search.Firstpath
