import Track4.Sp.Fn.Nauty.Dyn2

/-!
# `nauty()`: the nine `DYNALLOC1`s in the process (indices 187 to 321)

`pdyn` chains `d0` … `d8` with `zcall`: from index 187 with nauty.c's size statics zero, to
index 321 (after `firsttc`'s `nauty_zalloc`) with the nine fresh zero blocks.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

/-- nauty.c's statics after the nine size stores and the first eight pointer stores. -/
def dynB (b : NautyF → Int) (M n p0 p1 p2 p3 p4 p5 p6 p7 : Nat) : NautyF → Int :=
  setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF
    (setF b .defltworkSz (2 * M : Nat)) .defltwork p0) .fixedptsSz M) .fixedpts p1) .activeSz M)
    .active p2) .workpermSz n) .workperm p3) .firstlabSz n) .firstlab p4) .canonlabSz n)
    .canonlab p5) .firstcodeSz (n + 2 : Nat)) .firstcode p6) .canoncodeSz (n + 2 : Nat))
    .canoncode p7) .firsttcSz (n + 2 : Nat)

/-- The frame after the `DYNALLOC`s: `m` at `0x38`, `n` at `0x3c`, scratch at `0x08`. -/
def dynF (fv : FrF → Int) (M n : Nat) : FrF → Int :=
  setF (setF (setF (setF (setF (setF (setF fv .l38 M) .l08 M) .l3c n) .l08 n) .l08 n)
    .l08 (n + 2 : Nat)) .l08 (n + 2 : Nat)

/-- The nine fresh blocks (the last allocation first). -/
def dynW (M n p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (W : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 p8) (fun _ => 0) (n + 2) ⋆
  (CellsAt 2 (BitVec.ofNat 64 p7) (fun _ => 0) (n + 2) ⋆
  (CellsAt 2 (BitVec.ofNat 64 p6) (fun _ => 0) (n + 2) ⋆
  (CellsAt 4 (BitVec.ofNat 64 p5) (fun _ => 0) n ⋆
  (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
  (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
  (CellsAt 8 (BitVec.ofNat 64 p2) (fun _ => 0) M ⋆
  (CellsAt 8 (BitVec.ofNat 64 p1) (fun _ => 0) M ⋆
  (CellsAt 8 (BitVec.ofNat 64 p0) (fun _ => 0) (2 * M) ⋆ W))))))))

/-- The blocks are not at `NULL` and do not wrap. -/
def DynOk (M n p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) : Prop :=
  0 < p0 ∧ p0 + 8 * (2 * M) ≤ 2 ^ 47 ∧ 0 < p1 ∧ p1 + 8 * M ≤ 2 ^ 47 ∧
  0 < p2 ∧ p2 + 8 * M ≤ 2 ^ 47 ∧ 0 < p3 ∧ p3 + 4 * n ≤ 2 ^ 47 ∧
  0 < p4 ∧ p4 + 4 * n ≤ 2 ^ 47 ∧ 0 < p5 ∧ p5 + 4 * n ≤ 2 ^ 47 ∧
  0 < p6 ∧ p6 + 2 * (n + 2) ≤ 2 ^ 47 ∧ 0 < p7 ∧ p7 + 2 * (n + 2) ≤ 2 ^ 47 ∧
  0 < p8 ∧ p8 + 4 * (n + 2) ≤ 2 ^ 47

/-- The size statics the `DYNALLOC`s test are zero. -/
structure SzZero (b : NautyF → Int) : Prop where
  d : b .defltworkSz = 0
  f : b .fixedptsSz = 0
  a : b .activeSz = 0
  w : b .workpermSz = 0
  fl : b .firstlabSz = 0
  cl : b .canonlabSz = 0
  fc : b .firstcodeSz = 0
  cc : b .canoncodeSz = 0
  tc : b .firsttcSz = 0

theorem setF_app {α : Type} [DecidableEq α] (b : α → Int) (f g : α) (v : Int) :
    setF b f v g = if g = f then v else b g := by
  by_cases h : g = f
  · subst h; simp [setF]
  · simp [setF_ne _ _ h, h]

section
attribute [local instance] chunk025_layout

set_option maxHeartbeats 1000000 in
/-- **Indices 187 to 321 in the process.** -/
theorem pdyn (os : OS) (s : MachineData) (b : NautyF → Int) (fv : FrF → Int)
    (W : Mem 64 → Prop) (sp : BitVec 64) (M n : Nat)
    (hm : s.dmem =⋆ DynMem sp b fv W) (hsp : s.regs.rsp.toBitVec = sp - 136)
    (hal : (sp - 144).toNat % 16 = 8) (hdf : s.df = false) (hbm : b .m = M) (hbn : b .n = n)
    (hz : SzZero b) (hM0 : 0 < M) (hM : M ≤ 1024) (hn0 : 0 < n) (hn : n ≤ 64 * M) :
    Eventually (Proc.step sparseImage) (Pt (A 321) (fun os' d => os' = os ∧
      ∃ p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat, DynOk M n p0 p1 p2 p3 p4 p5 p6 p7 p8 ∧
      d.regs.rax.toBitVec = BitVec.ofNat 64 p8 ∧
      d.regs.rsp.toBitVec = sp - 136 ∧ d.df = false ∧ SavedRegs s d ∧
      (d.dmem =⋆ DynMem sp (dynB b M n p0 p1 p2 p3 p4 p5 p6 p7) (dynF fv M n)
        (dynW M n p0 p1 p2 p3 p4 p5 p6 p7 p8 W)))) ⟨⟨s, A 187⟩, os, none⟩ := by
  have hn' : n < 2 ^ 17 := by omega
  refine pt_trans (zcall (d0 s b fv _ sp M hm hsp hbm hz.d hM0 hM) hal hdf (by omega))
    fun os0 d0' ⟨ho0, p0, hr0, hp00, hp0, hs0, hf0, hv0, hm0⟩ => ?_
  refine pt_trans (zcall (d1 d0' _ _ _ sp M p0 hm0 hs0 hr0 hp00 (by omega) (by simp [setF])
    (by simp [setF_app, hz.f]) hM0 hM) hal hf0 (by omega))
    fun os1 d1' ⟨ho1, p1, hr1, hp10, hp1, hs1, hf1, hv1, hm1⟩ => ?_
  refine pt_trans (zcall (d2 d1' _ _ _ sp M p1 hm1 hs1 hr1 hp10 (by omega) (by simp [setF])
    (by simp [setF_app, hz.a]) (by omega) (by omega)) hal hf1 (by omega))
    fun os2 d2' ⟨ho2, p2, hr2, hp20, hp2, hs2, hf2, hv2, hm2⟩ => ?_
  refine pt_trans (zcall (d3 d2' _ _ _ sp n p2 hm2 hs2 hr2 hp20 (by omega)
    (by simp [setF_app, hbn]) (by simp [setF_app, hz.w]) hn0 (by omega)) hal hf2 (by omega))
    fun os3 d3' ⟨ho3, p3, hr3, hp30, hp3, hs3, hf3, hv3, hm3⟩ => ?_
  refine pt_trans (zcall (d4 d3' _ _ _ sp n p3 hm3 hs3 hr3 hp30 (by omega) (by simp [setF])
    (by simp [setF_app, hz.fl]) hn0 (by omega)) hal hf3 (by omega))
    fun os4 d4' ⟨ho4, p4, hr4, hp40, hp4, hs4, hf4, hv4, hm4⟩ => ?_
  refine pt_trans (zcall (d5 d4' _ _ _ sp n p4 hm4 hs4 hr4 hp40 (by omega) (by simp [setF])
    (by simp [setF_app, hz.cl]) hn0 (by omega)) hal hf4 (by omega))
    fun os5 d5' ⟨ho5, p5, hr5, hp50, hp5, hs5, hf5, hv5, hm5⟩ => ?_
  refine pt_trans (zcall (d6 d5' _ _ _ sp n p5 hm5 hs5 hr5 hp50 (by omega) (by simp [setF_app])
    (by simp [setF_app, hz.fc]) hn0 (by omega)) hal hf5 (by omega))
    fun os6 d6' ⟨ho6, p6, hr6, hp60, hp6, hs6, hf6, hv6, hm6⟩ => ?_
  refine pt_trans (zcall (d7 d6' _ _ _ sp (n + 2) p6 hm6 hs6 hr6 hp60 (by omega) (by simp [setF])
    (by simp [setF_app, hz.cc]) (by omega) (by omega)) hal hf6 (by omega))
    fun os7 d7' ⟨ho7, p7, hr7, hp70, hp7, hs7, hf7, hv7, hm7⟩ => ?_
  refine pt_weaken (zcall (d8 d7' _ _ _ sp (n + 2) p7 hm7 hs7 hr7 hp70 (by omega) (by simp [setF])
    (by simp [setF_app, hz.tc]) (by omega) (by omega)) hal hf7 (by omega))
    fun os8 d8' ⟨ho8, p8, hr8, hp80, hp8, hs8, hf8, hv8, hm8⟩ => ?_
  refine ⟨by subst ho0 ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8; rfl, p0, p1, p2, p3, p4, p5, p6, p7, p8,
    ⟨hp00, hp0, hp10, hp1, hp20, hp2, hp30, hp3, hp40, hp4, hp50, hp5, hp60, hp6, hp70, hp7, hp80,
      hp8⟩, hr8, hs8, hf8, ?_, hm8⟩
  open NautyCommon in
  exact savedRegs_trans (savedRegs_trans (savedRegs_trans (savedRegs_trans hv0 hv1)
    (savedRegs_trans hv2 hv3)) (savedRegs_trans (savedRegs_trans hv4 hv5)
    (savedRegs_trans hv6 hv7))) hv8

end

end Track4.Sp.Fn.NautyBody
