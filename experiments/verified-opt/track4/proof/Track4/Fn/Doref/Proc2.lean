import Track4.Fn.Doref.Proc
import Track4.Fn.Doref.Scan
import Track4.Fn.Doref.Alloc

/-!
# `doref` in the process: the `DYNALLOC1` and the scan

* `scan_proc` (`L407485`): the scan of `active`, then `ref_proc`.
* `alloc_proc` (`L407461`): `nauty_zalloc(4 n)` through its contract; the block is not null, so
  `alloc_error` is not reached (`seg_stored`); the old block goes back to the heap; `scan_proc`.
* `free_proc` (`L407790`): `free(workperm)` through its contract, then `alloc_proc`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Doref

open Track4.Dense Track4.NautyState Track4.RefineC

theorem body_front {m : Mem 64} {P : DP} {vs ws : Nat → Int} {Q Z : Mem 64 → Prop}
    (h : m =⋆ Body P vs ws (Q ⋆ Z)) : m =⋆ Q ⋆ (Z ⋆ rest P vs ws (Q ⋆ Z) 16) := by
  have h1 : m =⋆ (Q ⋆ Z) ⋆ rest P vs ws (Q ⋆ Z) 16 := body_get h 16 (by decide)
  rw [sep_assoc] at h1; exact h1

theorem cells_dyn4 {q n : Nat} {m : Mem 64} (hq : q + 4 * n ≤ 2 ^ 47)
    (h : CellsAt 4 (BitVec.ofNat 64 q) (fun _ => 0) n m) : DynBlock 4 (n : Int) (q : Int) m := by
  refine DynBlock.intro (by omega) (Or.inr ⟨by omega, by simp; omega⟩) ?_
  rw [Int.toNat_natCast, BitVec.ofInt_natCast]
  exact CellsAt.owned 4 _ _ n m (by omega) h

set_option maxHeartbeats 1000000 in
/-- **`L407485` to the postcondition.** -/
theorem scan_proc (C : Cfg) (hC : C.Ref) (os : OS) (t : MachineData) (ws0 : Nat → Int)
    (hA : C.Args t) (hpre : RefinePre C.n C.M C.level C.lab C.ptn C.numcells)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hd : C.d < 2 ^ 32)
    (s : MachineData) (hs : Mid C t s) (vs : Nat → Int) (hv : VsOk t vs) (lo c q : Int)
    (hm : s.dmem =⋆ Body (C.P t.regs.rsp.toBitVec) vs (WS t ws0) (XB C lo c q))
    (hinv : RomInv denseImage.romMem bitTbl 512 s) :
    Eventually (Proc.step denseImage) (C.Goal os t)
      ⟨⟨s, (letI := chunk042_layout; chunk042.toExecutable.addrOf 32)⟩, os, none⟩ := by
  obtain ⟨bm, Fm, hbm, hbmv, hmM⟩ :=
    int_slot hm 14 ((C.P t.regs.rsp.toBitVec).r + 80) (C.P t.regs.rsp.toBitVec).M (by decide) rfl
  have hset := body_mono hm (X' := SetAt C.pact C.M (initSt C.lab C.ptn C.active C.numcells).active ⋆
      (GraphAt C.g C.M C.gw C.ctx.g ⋆ CellsAt 4 C.pl (arrInt (initSt C.lab C.ptn C.active C.numcells).lab) C.n ⋆
        CellsAt 4 C.pp (arrInt (initSt C.lab C.ptn C.active C.numcells).ptn) C.n ⋆
        cell 4 C.pnc (initSt C.lab C.ptn C.active C.numcells).numcells ⋆ Owned (4 * C.n) C.pcnt ⋆
        NaugraphAt C.dnSz C.dn ⋆ XW c q (Heap ⋆ (cell 4 0x43037c#64 lo ⋆ (DynBlock 4 c q ⋆
        (Owned 4 C.pcode ⋆ (Owned 4 C.pq ⋆ C.R)))))))
    (fun _ h => dsep_conv (by simp only [XB, XW, Cfg.W0, RefineMem]; ac_rfl) h)
  obtain ⟨m1, m2, hu, hdj, ⟨w, -, hcw⟩, h2⟩ := body_front hset
  have hcells : s.dmem =⋆ CellsAt 8 C.pact (words w) C.M ⋆ _ := ⟨m1, m2, hu, hdj, hcw, h2⟩
  refine run042 (seg_scan s t.regs.rsp.toBitVec C.M C.pact (words w) hpre.M0
    (by have := hpre.Mlt; omega) (by rw [hs.rsp]) hs.r15 hbm hbmv hmM
    (fun i hi => CellsAt.load hcells hi)) hinv ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hdm, hdf, hrsp, hrbx, -, hr13, hr14, hr15⟩ hinv1
  simp only at hpc1 hdm hdf hrsp hrbx hr13 hr14 hr15 hinv1
  subst hpc1
  have hmid : Mid C t d1 := ⟨by rw [hrsp]; exact hs.rsp, by rw [hdf]; exact hs.df,
    by rw [hrbx]; exact hs.rbx, by rw [hr13]; exact hs.r13, by rw [hr14]; exact hs.r14,
    by rw [hr15]; exact hs.r15⟩
  refine run042 (seg_ref (C.P t.regs.rsp.toBitVec) d1 vs (WS t ws0) (XB C lo c q)
    (by rw [hmid.rsp]; rfl) (by rw [hdm]; exact hm)) hinv1 ?_
  intro st2 hst2 hinv2
  exact ref_proc C hC os t ws0 hA hpre hal hd d1 hmid vs hv lo c q st2 hst2 hinv2

set_option maxHeartbeats 1000000 in
/-- **`L407461` (`workperm_sz = n; workperm = nauty_zalloc(4 n)`) to the postcondition.** -/
theorem alloc_proc (C : Cfg) (hC : C.Ref) (os : OS) (t : MachineData) (ws0 : Nat → Int)
    (hA : C.Args t) (hpre : RefinePre C.n C.M C.level C.lab C.ptn C.numcells)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hd : C.d < 2 ^ 32)
    (s : MachineData) (hs : Mid C t s) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 C.n)
    (vs : Nat → Int) (hv : VsOk t vs) (lo cap p : Int)
    (hm : s.dmem =⋆ Body (C.P t.regs.rsp.toBitVec) vs (WS t ws0) (XB C lo cap p))
    (hinv : RomInv denseImage.romMem bitTbl 512 s) :
    Eventually (Proc.step denseImage) (C.Goal os t)
      ⟨⟨s, (letI := chunk042_layout; chunk042.toExecutable.addrOf 25)⟩, os, none⟩ := by
  have hn := hpre.nlt
  refine run042 (seg_alloc (C.P t.regs.rsp.toBitVec) s vs (WS t ws0) cap p _ hs.rsp hrbp
    (by show C.n < 2 ^ 31; omega) hm) hinv ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hrsp1, hK, hrdi, hm1⟩ hinv1
  simp only at hpc1 hrsp1 hK hrdi hm1 hinv1
  subst hpc1
  have hz := zcall_mem _ _ _ hm1 (ra' := zallocRet) (by simp [upd])
  rw [← hrsp1] at hz
  rw [show (letI := chunk042_layout; chunk042.toExecutable.addrOf 29 + -21589) = denseNautyZalloc
    from dorefZalloc_target]
  refine ProcSpec.call (dense_nauty_zalloc_cells_romInv bitTbl 512 bit_rom 4 C.n _ zallocRet)
    ⟨⟨⟨by show d1.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp1]; simp only [Cfg.P]; bv_omega,
      by rw [hK.1, hs.df], hz⟩, by rw [hrdi]; rfl, by omega⟩, hinv1⟩ ?_
  rintro os' s' ⟨⟨rfl, q, hrax, -, hq0, hq, hrsp', hdf', hsv, hm'⟩, hinv'⟩
  rw [hrsp1] at hm' hrsp'
  obtain ⟨vs2, hvs2, hb⟩ := zret_mem _ _ _ hm'
  refine run042 (seg_stored (C.P t.regs.rsp.toBitVec) s' vs2 (WS t ws0) _ p _ q hrax hq0
    (by have := hpre.n0; show q < 2 ^ 47; omega) hb) hinv' ?_
  rintro ⟨d3, pc3⟩ ⟨hpc3, hrsp3, hK3, -, hm3⟩ hinv3
  simp only at hpc3 hrsp3 hK3 hm3 hinv3
  subst hpc3
  have hm4 := body_mono hm3 (X' := XB C lo (C.n : Int) (q : Int)) (fun _ h => by
    have h1 : (Heap ⋆ DynBlock 4 cap p ⋆ (CellsAt 4 (BitVec.ofNat 64 q) (fun _ => 0) C.n ⋆
        (cell 8 0x430380#64 (C.n : Int) ⋆ (cell 8 0x430388#64 (q : Int) ⋆
        (cell 4 0x43037c#64 lo ⋆ C.W0))))) _ :=
      dsep_conv (by simp only [XW, Cfg.P]; ac_rfl) h
    have h2 := Heap.absorb (m := _) (R := _) (h1 : _)
    have h3 : (Heap ⋆ (DynBlock 4 (C.n : Int) (q : Int) ⋆
        (cell 8 0x430380#64 (C.n : Int) ⋆ (cell 8 0x430388#64 (q : Int) ⋆
        (cell 4 0x43037c#64 lo ⋆ C.W0))))) _ :=
      sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => cells_dyn4 (by omega) h) (fun _ h => h) h) h2
    exact dsep_conv (by simp only [XB, XW]; ac_rfl) h3)
  have hmid : Mid C t d3 := ⟨by rw [hrsp3, hrsp']; simp only [Cfg.P]; bv_omega,
    by rw [hK3.1, hdf'], by rw [hK3.2.1, hsv.1, hK.2.1]; exact hs.rbx,
    by rw [hK3.2.2.2.2.1, hsv.2.2.2.1, hK.2.2.2.2.1]; exact hs.r13,
    by rw [hK3.2.2.2.2.2.1, hsv.2.2.2.2.1, hK.2.2.2.2.2.1]; exact hs.r14,
    by rw [hK3.2.2.2.2.2.2, hsv.2.2.2.2.2, hK.2.2.2.2.2.2]; exact hs.r15⟩
  have hv2 : VsOk t vs2 := by
    obtain ⟨h6, h7, h8⟩ := hv
    refine ⟨?_, ?_, ?_⟩ <;> rw [hvs2 _ (by omega)] <;> simp [upd, *]
  exact scan_proc C hC _ t ws0 hA hpre hal hd d3 hmid vs2 hv2 lo _ _ hm4 hinv3

set_option maxHeartbeats 1000000 in
/-- **`L407790` (`free(workperm)`, `jmp L407461`) to the postcondition.** -/
theorem free_proc (C : Cfg) (hC : C.Ref) (os : OS) (t : MachineData) (ws0 : Nat → Int)
    (hA : C.Args t) (hpre : RefinePre C.n C.M C.level C.lab C.ptn C.numcells)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hd : C.d < 2 ^ 32)
    (s : MachineData) (hs : Mid C t s) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 C.n)
    (vs : Nat → Int) (hv : VsOk t vs) (lo cap p : Int)
    (hm : s.dmem =⋆ Body (C.P t.regs.rsp.toBitVec) vs (WS t ws0) (XB C lo cap p))
    (hinv : RomInv denseImage.romMem bitTbl 512 s) :
    Eventually (Proc.step denseImage) (C.Goal os t)
      ⟨⟨s, (letI := chunk042_layout; chunk042.toExecutable.addrOf 238)⟩, os, none⟩ := by
  refine run042 (seg_free (C.P t.regs.rsp.toBitVec) s vs (WS t ws0) cap p _ hs.rsp hm) hinv ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hrsp1, hK, hm1⟩ hinv1
  simp only at hpc1 hrsp1 hK hm1 hinv1
  subst hpc1
  obtain ⟨FR, hf⟩ := fcall_mem _ _ _ hm1 (ra' := freeRet) (by simp [upd])
  rw [← hrsp1] at hf
  rw [show (letI := chunk042_layout; chunk042.toExecutable.addrOf 241 + -22908) = denseFree
    from dorefFree_target]
  refine call_romInv bit_rom (dense_free_spec FR freeRet)
    ⟨by show d1.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp1]; simp only [Cfg.P]; bv_omega,
      by rw [hK.1, hs.df], hf⟩ hinv1 ?_
  rintro os' s' ⟨rfl, ⟨hrsp', hdf', hsv, -⟩, hdm, -⟩ hinv'
  rw [hrsp1] at hrsp'
  refine run042 (seg_jmp s') hinv' ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, rfl⟩ hinv2
  simp only at hpc2 hinv2
  subst hpc2
  have hmid : Mid C t d2 := ⟨by rw [hrsp']; simp only [Cfg.P]; bv_omega,
    hdf', by rw [hsv.1, hK.2.1]; exact hs.rbx,
    by rw [hsv.2.2.2.1, hK.2.2.2.2.1]; exact hs.r13,
    by rw [hsv.2.2.2.2.1, hK.2.2.2.2.2.1]; exact hs.r14,
    by rw [hsv.2.2.2.2.2, hK.2.2.2.2.2.2]; exact hs.r15⟩
  have hv2 : VsOk t (upd vs 4 freeRet.toBitVec.toInt) := by
    obtain ⟨h6, h7, h8⟩ := hv
    exact ⟨by simp [upd, h6], by simp [upd, h7], by simp [upd, h8]⟩
  exact alloc_proc C hC _ t ws0 hA hpre hal hd d2 hmid (by rw [hsv.2.1, hK.2.2.1]; exact hrbp)
    _ hv2 lo cap p (by rw [hdm]; exact hm1) hinv2

end Track4.Fn.Doref
