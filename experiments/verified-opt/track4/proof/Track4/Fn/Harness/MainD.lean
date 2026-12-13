import Track4.Fn.Harness.MainC

/-!
# `main` (chunk 0): the six `nauty_zalloc` calls, composed in the process

`zcall`: a call of `nauty_zalloc(k n)` from a step1 segment, in the process.
`zalloc_seg`: from `Z1` (after the first call) to the colour loop's entry (`addrOf 53`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top

/-- A call of `nauty_zalloc(kk n)` at the end of a step1 segment, in the process. -/
theorem zcall {P : Proc → Prop} {os : OS} {init : MachineState} {ret target : Int64}
    {S : BitVec 64} (kk n : Nat) (F : Mem 64 → Prop) (Q : MachineData → Prop)
    (hS : S.toNat % 16 = 0) (hb : kk * n ≤ 2 ^ 40) (ht : TT init.data)
    (htgt : target = denseNautyZalloc)
    (hseg : Eventually (step1 denseImage.exe) (fun st => st.pc = target ∧
      st.data.regs.rsp.toBitVec = S - 8 ∧ st.data.df = false ∧ st.data.regs.rdi.toNat = kk * n ∧
      Q st.data ∧ (st.data.dmem =⋆ RetCell ret (S - 8) ⋆ (Reserve 24 (S - 8) ⋆ (Heap ⋆ F)))) init)
    (hk : ∀ d s (p : Nat), Q d → SavedRegs d s → s.regs.rsp.toBitVec = S → s.df = false →
      s.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p + kk * n ≤ 2 ^ 47 →
      (s.dmem =⋆ Owned 8 (S - 8) ⋆ (Reserve 24 (S - 8) ⋆ (Heap ⋆
        (CellsAt kk (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ F)))) → TT s →
      Eventually (Proc.step denseImage) P ⟨⟨s, ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨init, os, none⟩ := by
  refine lift_tt hseg ht ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf, hrdi, hq, hm⟩ htt
  simp only at hpc hrsp hdf hrdi hq hm htt ⊢
  subst hpc
  rw [htgt]
  refine ProcSpec.call (ProcSpec.tt (dense_nauty_zalloc_cells kk n F ret))
    ⟨⟨⟨?_, hdf, by rw [hrsp]; exact hm⟩, hrdi, hb⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  rintro os' s ⟨⟨hos, p, hrax, -, hp0, hp, hrsp', hdf', hsav, hm'⟩, htt'⟩
  rw [hos]
  rw [hrsp] at hm' hrsp'
  exact hk d s p hq hsav (by rw [hrsp']; bv_omega) hdf' hrax hp0 hp hm' htt'

theorem o32_split (sp : BitVec 64) :
    Owned 32 (sp + 8) = Owned 8 (sp + 8) ⋆ (Owned 8 (sp + 16) ⋆ (Owned 8 (sp + 24) ⋆
      Owned 8 (sp + 32))) := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega)]
  have a1 : sp + 8 + BitVec.ofNat 64 8 = sp + 16 := by bv_omega
  have a2 : sp + 16 + BitVec.ofNat 64 8 = sp + 24 := by bv_omega
  have a3 : sp + 24 + BitVec.ofNat 64 8 = sp + 32 := by bv_omega
  rw [a1, a2, a3]

theorem o136_split (sp : BitVec 64) :
    Owned 136 (sp + 48) = Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 8 (sp + 64) ⋆
      (Owned 8 (sp + 72) ⋆ (Owned 88 (sp + 80) ⋆ Owned 16 (sp + 168))))) := by
  rw [show (136 : Nat) = 8 + (8 + (8 + (8 + (88 + 16)))) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
    Owned.split 88 _ _ (by omega)]
  have a4 : sp + 48 + BitVec.ofNat 64 8 = sp + 56 := by bv_omega
  have a5 : sp + 56 + BitVec.ofNat 64 8 = sp + 64 := by bv_omega
  have a6 : sp + 64 + BitVec.ofNat 64 8 = sp + 72 := by bv_omega
  have a7 : sp + 72 + BitVec.ofNat 64 8 = sp + 80 := by bv_omega
  have a8 : sp + 80 + BitVec.ofNat 64 88 = sp + 168 := by bv_omega
  rw [a4, a5, a6, a7, a8]

section Z
attribute [local instance] chunk000_layout

/-- `main`'s frame at the colour loop's entry. -/
def Fr1 (n p2 p4 p5 p6 : Nat) (sp : BitVec 64) : Mem 64 → Prop :=
  cell 8 sp (n : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆
  (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆
  (cell 8 (sp + 32) ((8 * (n * ((n - 1) / 64 + 1)) : Nat) : Int) ⋆
  (cell 4 (sp + 40) (((n - 1) / 64 + 1 : Nat) : Int) ⋆ (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆
  (cell 8 (sp + 48) (p2 : Int) ⋆ (cell 8 (sp + 56) (p5 : Int) ⋆
  (cell 8 (sp + 64) (((n - 1) / 64 + 1 : Nat) : Int) ⋆
  (Owned 8 (sp + 72) ⋆ (Owned 88 (sp + 80) ⋆ Owned 16 (sp + 168))))))))))))

/-- The six zeroed arrays: colour, lab, ptn, orbits (4 n bytes), g, canong (8 m n bytes). -/
def Arr6 (n p1 p2 p3 p4 p5 p6 : Nat) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
  (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
  (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) (n * ((n - 1) / 64 + 1)) ⋆
  CellsAt 8 (BitVec.ofNat 64 p6) (fun _ => 0) (n * ((n - 1) / 64 + 1))))))

/-- Bounds of the six blocks `nauty_zalloc` returned. -/
def Blk6 (n p1 p2 p3 p4 p5 p6 : Nat) : Prop :=
  0 < p1 ∧ p1 + 4 * n ≤ 2 ^ 47 ∧ 0 < p2 ∧ p2 + 4 * n ≤ 2 ^ 47 ∧ 0 < p3 ∧ p3 + 4 * n ≤ 2 ^ 47 ∧
  0 < p4 ∧ p4 + 4 * n ≤ 2 ^ 47 ∧ 0 < p5 ∧ p5 + 8 * (n * ((n - 1) / 64 + 1)) ≤ 2 ^ 47 ∧
  0 < p6 ∧ p6 + 8 * (n * ((n - 1) / 64 + 1)) ≤ 2 ^ 47

/-- At the colour loop's entry (`addrOf 53`), before any colour is read. -/
def C0 (n : Nat) (xs : List Int) (sp : BitVec 64) (t0 : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (out0 : List (Nat × List UInt8)) (os : OS) (s : MachineData) : Prop :=
  ∃ (p1 p2 p3 p4 p5 p6 : Nat) (I : List UInt8), Blk6 n p1 p2 p3 p4 p5 p6 ∧
    s.regs.rsp.toBitVec = sp ∧ s.df = false ∧
    s.regs.rbx.toBitVec = BitVec.ofNat 64 p1 + BitVec.ofNat 64 (4 * n) ∧
    s.regs.rbp.toBitVec = 0#64 ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 p1 ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 p3 ∧ s.regs.r14.toBitVec = BitVec.ofNat 64 p1 ∧
    s.regs.r15.toBitVec = BitVec.ofNat 64 (n - 1) ∧ os.out = out0 ∧ LinesLeft xs I ∧
    (s.dmem =⋆ Heap ⋆ (Arr6 n p1 p2 p3 p4 p5 p6 ⋆ (Fr1 n p2 p4 p5 p6 sp ⋆
      (Owned 8 (sp - 8) ⋆ (Low n sp ⋆ (InState os.stdin I ⋆ (OutState out0 [] ⋆
      (Stat ⋆ Top sp t0 ra R))))))))

theorem nM_le {n : Nat} (hn : n ≤ 65536) : n * ((n - 1) / 64 + 1) ≤ 2 ^ 26 := by
  have h1 : (n - 1) / 64 + 1 ≤ 1024 := by omega
  calc n * ((n - 1) / 64 + 1) ≤ 65536 * 1024 := Nat.mul_le_mul hn h1
    _ = 2 ^ 26 := by decide

/-- The frame of the 2nd..4th allocations (after the colour array). -/
def ZF2 (n p1 M : Nat) (sp : BitVec 64) (W : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ (Owned 8 (sp + 8) ⋆
    (cell 4 (sp + 40) (M : Int) ⋆ (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 32) ⋆
    (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 16) ⋆ (Owned 8 (sp + 24) ⋆ (Owned 8 (sp + 56) ⋆ W))))))))

/-- The frame of the 5th and 6th allocations. -/
def ZF5 (n p1 p2 p3 p4 M : Nat) (sp : BitVec 64) (W : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 16) ⋆
      (Owned 8 (sp + 24) ⋆ (Owned 8 (sp + 56) ⋆
      (cell 8 (sp + 8) (p4 : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 64) (M : Int) ⋆
      (cell 8 (sp + 32) ((8 * (n * M) : Nat) : Int) ⋆ W)))))))))))

set_option maxHeartbeats 8000000 in
/-- From the first allocation's return to the colour loop: five more `nauty_zalloc` calls. -/
theorem zalloc_seg {n : Nat} (xs : List Int) (sp : BitVec 64) (t0 : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (out0 : List (Nat × List UInt8)) (os : OS) (s : MachineData)
    (hn0 : 0 < n) (hn : n ≤ 65536) (hal : sp.toNat % 16 = 0)
    (hz : Z1 n xs sp t0 ra R out0 os s) (htt : TT s) {P : Proc → Prop}
    (hk : ∀ os' s', C0 n xs sp t0 ra R out0 os' s' → TT s' →
      Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 53⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 22⟩, os, none⟩ := by
  obtain ⟨p1, I, hsp, hdf, hrax, hp10, hp1, hr12, hrbp, hr15, hout, hll, hm⟩ := hz
  have hnM := nM_le hn
  have hL := mainStack_lt hn
  have hL0 : 264 ≤ mainStack n := by simp only [mainStack]; omega
  unfold Fr0 Low at hm
  rw [reserve_cut _ 24 _ (by omega) (by omega), o32_split, o136_split] at hm
  have hm0 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Reserve 24 (sp - 8) ⋆ (Heap ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ (Owned 8 (sp + 8) ⋆
      (cell 4 (sp + 40) (((n - 1) / 64 + 1 : Nat) : Int) ⋆ (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 32) ⋆
      (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 16) ⋆ (Owned 8 (sp + 24) ⋆ (Owned 8 (sp + 56) ⋆
      (cell 8 sp (n : Int) ⋆ (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆ (Owned 8 (sp + 72) ⋆
      (Owned 88 (sp + 80) ⋆ (Owned 16 (sp + 168) ⋆
      (Reserve (mainStack n - 240 - 24) (sp - 8 - BitVec.ofNat 64 24) ⋆
      (InState os.stdin I ⋆ (OutState out0 [] ⋆ (Stat ⋆ Top sp t0 ra R)))))))))))))))))))) := by
    rw [hsp]; ecancel
  clear hm
  generalize hW : (cell 8 sp (n : Int) ⋆ (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆ (Owned 8 (sp + 72) ⋆
      (Owned 88 (sp + 80) ⋆ (Owned 16 (sp + 168) ⋆
      (Reserve (mainStack n - 240 - 24) (sp - 8 - BitVec.ofNat 64 24) ⋆
      (InState os.stdin I ⋆ (OutState out0 [] ⋆ (Stat ⋆ Top sp t0 ra R))))))))) = W at hm0
  have hM0 : 1 ≤ (n - 1) / 64 + 1 := by omega
  generalize hM : (n - 1) / 64 + 1 = M at hm0 hnM hM0
  have hnM1 : 0 < n * M := Nat.mul_pos hn0 hM0
  have hM1 : M ≤ 1024 := by omega
  -- call 2 (lab)
  refine zcall 4 n (ZF2 n p1 M sp W)
    (fun d => d.regs.r14.toBitVec = BitVec.ofNat 64 p1 ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.rbp = s.regs.rbp ∧ d.regs.r15 = s.regs.r15) hal (by omega) htt c0_z25 (by
    rw [denseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', hrdi, hr14', hr12', hrbp', hr15', _, _, hm'⟩ =>
      ⟨hpc, by rw [hrsp, hsp], by rw [hdf', hdf],
       by rw [hrdi, ← UInt64.toNat_toBitVec, hr12, BitVec.toNat_ofNat]; omega,
       ⟨by rw [hr14']; exact hrax, hr12', hrbp', hr15'⟩, by rw [hsp] at hm'; exact hm'⟩)
      (chunk000_eventually' (g22_seg s _ hm0))) ?_
  rintro d2 s2 p2 ⟨hq14, hq12, hqbp, hq15⟩ ⟨-, sbp, s12, -, s14, s15⟩ hrsp2 hdf2 hrax2 hp20 hp2 hm2 htt2
  -- call 3 (ptn)
  refine zcall 4 n (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆ ZF2 n p1 M sp W)
    (fun d => d.regs.r14.toBitVec = BitVec.ofNat 64 p1 ∧
      d.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.rbp = s.regs.rbp ∧ d.regs.r15 = s.regs.r15) hal (by omega) htt2 c0_z28 (by
    rw [denseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', hrdi, hrbx', hr12', hrbp', hr15', hr14', _, hm'⟩ =>
      ⟨hpc, by rw [hrsp, hrsp2], by rw [hdf', hdf2],
       by rw [hrdi, ← UInt64.toNat_toBitVec, s12, hq12, hr12, BitVec.toNat_ofNat]; omega,
       ⟨by rw [hr14']; show s2.regs.r14.toBitVec = _; rw [s14]; exact hq14,
        by rw [hrbx']; exact hrax2, by rw [hr12', s12, hq12], by rw [hrbp', sbp, hqbp],
        by rw [hr15', s15, hq15]⟩, by rw [hrsp2] at hm'; exact hm'⟩)
      (chunk000_eventually' (g25_seg s2 (Reserve 24 (sp - 8) ⋆ (Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆ ZF2 n p1 M sp W))) (by rw [hrsp2]; exact hm2)))) ?_
  rintro d3 s3 p3 ⟨hq14, hqbx, hq12, hqbp, hq15⟩ ⟨sbx, sbp, s12, -, s14, s15⟩ hrsp3 hdf3 hrax3 hp30 hp3 hm3 htt3
  -- call 4 (orbits)
  refine zcall 4 n (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆ ZF2 n p1 M sp W))
    (fun d => d.regs.r14.toBitVec = BitVec.ofNat 64 p1 ∧
      d.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧ d.regs.r13.toBitVec = BitVec.ofNat 64 p3 ∧
      d.regs.r12 = s.regs.r12 ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r15 = s.regs.r15) hal (by omega)
    htt3 c0_z31 (by
    rw [denseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', hrdi, hr13', hr12', hrbp', hr15', hr14', hrbx', hm'⟩ =>
      ⟨hpc, by rw [hrsp, hrsp3], by rw [hdf', hdf3],
       by rw [hrdi, ← UInt64.toNat_toBitVec, s12, hq12, hr12, BitVec.toNat_ofNat]; omega,
       ⟨by rw [hr14']; show s3.regs.r14.toBitVec = _; rw [s14]; exact hq14,
        by rw [hrbx']; show s3.regs.rbx.toBitVec = _; rw [sbx]; exact hqbx,
        by rw [hr13']; exact hrax3, by rw [hr12', s12, hq12], by rw [hrbp', sbp, hqbp],
        by rw [hr15', s15, hq15]⟩, by rw [hrsp3] at hm'; exact hm'⟩)
      (chunk000_eventually' (g28_seg s3 (Reserve 24 (sp - 8) ⋆ (Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆ ZF2 n p1 M sp W)))) (by rw [hrsp3]; exact hm3)))) ?_
  rintro d4 s4 p4 ⟨hq14, hqbx, hq13, hq12, hqbp, hq15⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hrsp4 hdf4 hrax4 hp40 hp4 hm4 htt4
  -- call 5 (g)
  have hm4' : s4.dmem =⋆ Owned 8 (s4.regs.rsp.toBitVec + 8) ⋆
      (cell 4 (s4.regs.rsp.toBitVec + 40) (M : Int) ⋆ (Owned 8 (s4.regs.rsp.toBitVec + 64) ⋆
      (Owned 8 (s4.regs.rsp.toBitVec + 32) ⋆ (Owned 8 (s4.regs.rsp.toBitVec - 8) ⋆
      (Reserve 24 (sp - 8) ⋆ (Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 16) ⋆
      (Owned 8 (sp + 24) ⋆ (Owned 8 (sp + 56) ⋆ W)))))))))))))) := by
    rw [hrsp4]; unfold ZF2 at hm4; ecancel
  have hrbp4 : s4.regs.rbp.toBitVec = BitVec.ofNat 64 n := by rw [sbp, hqbp, hrbp]
  refine zcall 8 (n * M) (ZF5 n p1 p2 p3 p4 M sp W)
    (fun d => d.regs.r14.toBitVec = BitVec.ofNat 64 p1 ∧
      d.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧ d.regs.r13.toBitVec = BitVec.ofNat 64 p3 ∧
      d.regs.r12.toBitVec = BitVec.ofNat 64 (8 * (n * M)) ∧ d.regs.r15 = s.regs.r15) hal (by omega)
    htt4 c0_z39 (by
    rw [denseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', hrdi, hr12', hr13', hr14', hrbx', hr15', hm'⟩ =>
      ⟨hpc, by rw [hrsp, hrsp4], by rw [hdf', hdf4],
       by rw [← UInt64.toNat_toBitVec, hrdi, BitVec.toNat_ofNat]; omega,
       ⟨by rw [hr14', s14]; exact hq14, by rw [hrbx', sbx]; exact hqbx, by rw [hr13', s13]; exact hq13,
        hr12', by rw [hr15', s15, hq15]⟩, by rw [hrsp4] at hm'; unfold ZF5; ecancel⟩)
      (chunk000_eventually' (g31_seg s4 n M p4 _ (by omega) (by omega) (by omega) hrax4 hrbp4 hm4'))) ?_
  rintro d5 s5 p5 ⟨hq14, hqbx, hq13, hq12, hq15⟩ ⟨sbx, -, s12, s13, s14, s15⟩ hrsp5 hdf5 hrax5 hp50 hp5 hm5 htt5
  -- call 6 (canong)
  refine zcall 8 (n * M) (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) (n * M) ⋆ ZF5 n p1 p2 p3 p4 M sp W)
    (fun d => d.regs.r14.toBitVec = BitVec.ofNat 64 p1 ∧
      d.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧ d.regs.r13.toBitVec = BitVec.ofNat 64 p3 ∧
      d.regs.rbp.toBitVec = BitVec.ofNat 64 p5 ∧ d.regs.r12.toBitVec = 0#64 ∧
      d.regs.r15 = s.regs.r15) hal (by omega) htt5 c0_z43 (by
    rw [denseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', hrdi, hrbp', hr12', hr13', hr15', hr14', hrbx', hm'⟩ =>
      ⟨hpc, by rw [hrsp, hrsp5], by rw [hdf', hdf5],
       by rw [hrdi, ← UInt64.toNat_toBitVec, s12, hq12, BitVec.toNat_ofNat]; omega,
       ⟨by rw [hr14', s14]; exact hq14, by rw [hrbx', sbx]; exact hqbx, by rw [hr13', s13]; exact hq13,
        by rw [hrbp']; exact hrax5, hr12', by rw [hr15', s15, hq15]⟩, by rw [hrsp5] at hm'; exact hm'⟩)
      (chunk000_eventually' (g39_seg s5 (Reserve 24 (sp - 8) ⋆ (Heap ⋆ (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) (n * M) ⋆ ZF5 n p1 p2 p3 p4 M sp W))) (by rw [hrsp5]; exact hm5)))) ?_
  rintro d6 s6 p6 ⟨hq14, hqbx, hq13, hqbp, hq12, hq15⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hrsp6 hdf6 hrax6 hp60 hp6 hm6 htt6
  -- the glue to the colour loop
  have hm6' : s6.dmem =⋆ Owned 8 (s6.regs.rsp.toBitVec + 48) ⋆ (Owned 8 (s6.regs.rsp.toBitVec + 16) ⋆
      (Owned 8 (s6.regs.rsp.toBitVec + 24) ⋆ (Owned 8 (s6.regs.rsp.toBitVec + 56) ⋆
      (Owned 8 (sp - 8) ⋆ (Reserve 24 (sp - 8) ⋆ (Heap ⋆
      (CellsAt 8 (BitVec.ofNat 64 p6) (fun _ => 0) (n * M) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) (n * M) ⋆
      (cell 8 (sp + 8) (p4 : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 64) (M : Int) ⋆
      (cell 8 (sp + 32) ((8 * (n * M) : Nat) : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ W)))))))))))))))) := by
    rw [hrsp6]; unfold ZF5 at hm6; ecancel
  refine lift_tt (by
    rw [denseImage_exe]
    exact chunk000_eventually' (g43_seg s6 n p2 p6 p1 p5 _ hn0 hn (by omega) (by omega) (by omega)
      (by rw [sbx]; exact hqbx) hrax6 (by rw [s15, hq15]; exact hr15) (by rw [s14]; exact hq14)
      (by rw [sbp]; exact hqbp) (by rw [s12]; exact hq12) hm6')) htt6 ?_
  rintro ⟨s7, pc7⟩ ⟨hpc7, hrsp7, hdf7, hrbx7, hrbp7, hr127, hr137, hr147, hr157, hm7⟩ htt7
  simp only at hpc7 hrsp7 hdf7 hrbx7 hrbp7 hr127 hr137 hr147 hr157 hm7 htt7 ⊢
  subst hpc7
  refine hk os s7 ⟨p1, p2, p3, p4, p5, p6, I, ⟨hp10, hp1, hp20, hp2, hp30, hp3, hp40, hp4, ?_, ?_, ?_, ?_⟩,
    by rw [hrsp7, hrsp6], by rw [hdf7, hdf6], hrbx7, hrbp7,
    by rw [hr127, s14]; exact hq14, by rw [hr137, s13]; exact hq13, by rw [hr147, s14]; exact hq14,
    by rw [hr157, s15, hq15]; exact hr15, hout, hll, ?_⟩ htt7
  · exact hp50
  · rw [hM]; exact hp5
  · exact hp60
  · rw [hM]; exact hp6
  rw [hrsp6] at hm7
  subst hW hM
  unfold Arr6 Fr1 Low
  rw [reserve_cut _ 24 _ (by omega) (by omega)]
  ecancel

end Z

end Track4.Fn.Harness.Main
