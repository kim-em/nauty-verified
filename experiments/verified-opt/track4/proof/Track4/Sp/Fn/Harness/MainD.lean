import Track4.Sp.Fn.Harness.MainC

/-!
# The sparse `main` (chunk 0): the four `nauty_zalloc(4 n)` calls, composed in the process

* `zcall`: a call of `nauty_zalloc(k n)` from a step1 segment, in the process.
* `C0`: the state at the colour loop's entry `L401090` (`addrOf 37`): the colour, `lab`,
  `ptn` and `orbits` arrays zeroed (`Arr4`), the frame `Fr1`.
* `zalloc_seg`: from `Z1` (after the first call, `addrOf 20`) to `C0`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN

/-- A call of `nauty_zalloc(kk n)` at the end of a step1 segment, in the process. -/
theorem zcall {P : Proc → Prop} {os : OS} {init : MachineState} {ret target : Int64}
    {S : BitVec 64} (kk n : Nat) (F : Mem 64 → Prop) (Q : MachineData → Prop)
    (hS : S.toNat % 16 = 0) (hb : kk * n ≤ 2 ^ 40) (ht : TT init.data)
    (htgt : target = sparseNautyZalloc)
    (hseg : Eventually (step1 sparseImage.exe) (fun st => st.pc = target ∧
      st.data.regs.rsp.toBitVec = S - 8 ∧ st.data.df = false ∧ st.data.regs.rdi.toNat = kk * n ∧
      Q st.data ∧ (st.data.dmem =⋆ RetCell ret (S - 8) ⋆ (Reserve 24 (S - 8) ⋆ (Heap ⋆ F)))) init)
    (hk : ∀ d s (p : Nat), Q d → SavedRegs d s → s.regs.rsp.toBitVec = S → s.df = false →
      s.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p % 16 = 0 → p + kk * n ≤ 2 ^ 47 →
      (s.dmem =⋆ Owned 8 (S - 8) ⋆ (Reserve 24 (S - 8) ⋆ (Heap ⋆
        (CellsAt kk (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ F)))) → TT s →
      Eventually (Proc.step sparseImage) P ⟨⟨s, ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨init, os, none⟩ := by
  refine lift_tt hseg ht ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf, hrdi, hq, hm⟩ htt
  simp only at hpc hrsp hdf hrdi hq hm htt ⊢
  subst hpc
  rw [htgt]
  refine ProcSpec.call (ProcSpec.tt (sparse_nauty_zalloc_cells kk n F ret))
    ⟨⟨⟨?_, hdf, by rw [hrsp]; exact hm⟩, hrdi, hb⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  rintro os' s ⟨⟨hos, p, hrax, h16, hp0, hp, hrsp', hdf', hsav, hm'⟩, htt'⟩
  rw [hos]
  rw [hrsp] at hm' hrsp'
  exact hk d s p hq hsav (by rw [hrsp']; bv_omega) hdf' hrax hp0 h16 hp hm' htt'

/-- The frame at the colour loop's entry. -/
def Fr1 (n p1 p4 : Nat) (sp : BitVec 64) : Mem 64 → Prop :=
  Owned 8 sp ⋆ (cell 8 (sp + 8) ((p1 + 4 * n : Nat) : Int) ⋆ (cell 8 (sp + 16) (n : Int) ⋆
    (Owned 4 (sp + 24) ⋆ (cell 4 (sp + 28) ((n - 1 : Nat) : Int) ⋆ (cell 8 (sp + 32) (p4 : Int) ⋆
    (cell 8 (sp + 40) (n : Int) ⋆ (cell 8 (sp + 48) ((4 * n : Nat) : Int) ⋆
    (cell 8 (sp + 56) (n : Int) ⋆ Owned 264 (sp + 64)))))))))

/-- The four arrays, zeroed: colour `p1`, `lab` `p2`, `ptn` `p3`, `orbits` `p4`. -/
def Arr4 (n p1 p2 p3 p4 : Nat) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
    (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n))

/-- The four blocks' bounds. -/
def Blk4 (n p1 p2 p3 p4 : Nat) : Prop :=
  0 < p1 ∧ p1 + 4 * n ≤ 2 ^ 47 ∧ 0 < p2 ∧ p2 + 4 * n ≤ 2 ^ 47 ∧ 0 < p3 ∧ p3 + 4 * n ≤ 2 ^ 47 ∧
    0 < p4 ∧ p4 + 4 * n ≤ 2 ^ 47

/-- The state at the colour loop's entry `L401090` (`addrOf 37`); `lab` (`p2`) is 16-aligned
(`nauty_zalloc`'s contract), so `4 ≤ lab` as `sparsenauty`'s `SnPre` needs. -/
def C0 (n : Nat) (xs : List Int) (sp : BitVec 64) (t0 : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (out0 : List (Nat × List UInt8)) (os : OS) (s : MachineData) : Prop :=
  ∃ (p1 p2 p3 p4 : Nat) (I : List UInt8), Blk4 n p1 p2 p3 p4 ∧ p2 % 16 = 0 ∧
    s.regs.rsp.toBitVec = sp ∧ s.df = false ∧
    s.regs.r14.toBitVec = BitVec.ofNat 64 p1 ∧ s.regs.r15.toBitVec = BitVec.ofNat 64 p1 ∧
    s.regs.rbp.toBitVec = 0#64 ∧ s.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 p3 ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) ∧
    os.out = out0 ∧ LinesLeft xs I ∧
    (s.dmem =⋆ Heap ⋆ (Arr4 n p1 p2 p3 p4 ⋆ (Fr1 n p1 p4 sp ⋆
      (Owned 8 (sp - 8) ⋆ (Low n sp ⋆ (InState os.stdin I ⋆ (OutState out0 [] ⋆
      (Stat ⋆ Top sp t0 ra R))))))))

theorem o16_split (sp : BitVec 64) :
    Owned 16 sp = Owned 8 sp ⋆ Owned 8 (sp + 8) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)]; rfl

theorem o16b_split (sp : BitVec 64) :
    Owned 16 (sp + 24) = Owned 4 (sp + 24) ⋆ (Owned 4 (sp + 28) ⋆ Owned 8 (sp + 32)) := by
  rw [show (16 : Nat) = 4 + (4 + 8) from rfl, Owned.split 4 _ _ (by omega),
    Owned.split 4 _ _ (by omega)]
  have a1 : sp + 24 + BitVec.ofNat 64 4 = sp + 28 := by bv_omega
  have a2 : sp + 28 + BitVec.ofNat 64 4 = sp + 32 := by bv_omega
  rw [a1, a2]

theorem o272_split (sp : BitVec 64) :
    Owned 272 (sp + 56) = Owned 8 (sp + 56) ⋆ Owned 264 (sp + 64) := by
  rw [show (272 : Nat) = 8 + 264 from rfl, Owned.split 8 _ _ (by omega)]
  have a1 : sp + 56 + BitVec.ofNat 64 8 = sp + 64 := by bv_omega
  rw [a1]

/-- What the 2nd..4th allocations' frame holds besides the arrays. -/
def W0 (n : Nat) (sp : BitVec 64) (_xs : List Int) (t0 : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (out0 : List (Nat × List UInt8)) (os : OS) (I : List UInt8) :
    Mem 64 → Prop :=
  Owned 8 sp ⋆ (Owned 8 (sp + 8) ⋆ (cell 8 (sp + 16) (n : Int) ⋆ (Owned 4 (sp + 24) ⋆
    (Owned 4 (sp + 28) ⋆ (Owned 8 (sp + 32) ⋆ (cell 8 (sp + 40) (n : Int) ⋆
    (cell 8 (sp + 48) ((4 * n : Nat) : Int) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 264 (sp + 64) ⋆
    (Reserve (mainStackS n - 384 - 24) (sp - 8 - BitVec.ofNat 64 24) ⋆
    (InState os.stdin I ⋆ (OutState out0 [] ⋆ (Stat ⋆ Top sp t0 ra R)))))))))))))

/-- What `g30_seg`'s frame holds besides the four slots it writes. -/
def W1 (n : Nat) (sp : BitVec 64) (_xs : List Int) (t0 : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (out0 : List (Nat × List UInt8)) (os : OS) (I : List UInt8)
    (p1 p2 p3 p4 : Nat) : Mem 64 → Prop :=
  Owned 8 (sp - 8) ⋆ (Reserve 24 (sp - 8) ⋆ (Heap ⋆ (Arr4 n p1 p2 p3 p4 ⋆
    (Owned 8 sp ⋆ (cell 8 (sp + 16) (n : Int) ⋆ (Owned 4 (sp + 24) ⋆ (cell 8 (sp + 40) (n : Int) ⋆
    (cell 8 (sp + 48) ((4 * n : Nat) : Int) ⋆ (Owned 264 (sp + 64) ⋆
    (Reserve (mainStackS n - 384 - 24) (sp - 8 - BitVec.ofNat 64 24) ⋆
    (InState os.stdin I ⋆ (OutState out0 [] ⋆ (Stat ⋆ Top sp t0 ra R)))))))))))))

section Z
attribute [local instance] chunk000_layout

set_option maxHeartbeats 8000000 in
/-- From the first allocation's return to the colour loop: three more `nauty_zalloc(4 n)`
calls (`lab`, `ptn`, `orbits`) and `g30_seg`. -/
theorem zalloc_seg {n : Nat} (xs : List Int) (sp : BitVec 64) (t0 : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (out0 : List (Nat × List UInt8)) (os : OS) (s : MachineData)
    (hn0 : 0 < n) (hn : n ≤ 65536) (hal : sp.toNat % 16 = 0)
    (hz : Z1 n xs sp t0 ra R out0 os s) (htt : TT s) {P : Proc → Prop}
    (hk : ∀ os' s', C0 n xs sp t0 ra R out0 os' s' → TT s' →
      Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 37⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 20⟩, os, none⟩ := by
  obtain ⟨p1, I, hsp, hdf, hrax, hp10, hp1, hr14, hrbp, hr13, hout, hll, hm⟩ := hz
  have hL := mainStackS_lt hn
  have hL0 : 408 ≤ mainStackS n := by simp only [mainStackS, sparsenautyStack]; omega
  unfold Fr0 Low at hm
  rw [reserve_cut _ 24 _ (by omega) (by omega), o16_split, o16b_split, o272_split] at hm
  have hm0 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ (Reserve 24 (sp - 8) ⋆ (Heap ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ W0 n sp xs t0 ra R out0 os I))) := by
    rw [hsp]; unfold W0; ecancel
  clear hm
  generalize hW : W0 n sp xs t0 ra R out0 os I = W at hm0
  -- call 2 (lab)
  refine zcall 4 n (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ W)
    (fun d => d.regs.r15.toBitVec = BitVec.ofNat 64 p1 ∧ d.regs.r14 = s.regs.r14 ∧
      d.regs.rbp = s.regs.rbp ∧ d.regs.r13 = s.regs.r13) hal (by omega) htt c0_z23 (by
    rw [sparseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', hrdi, hr15', hr14', hrbp', hr13', _, _, hm'⟩ =>
      ⟨hpc, by rw [hrsp, hsp], by rw [hdf', hdf],
       by rw [hrdi, ← UInt64.toNat_toBitVec, hr14, BitVec.toNat_ofNat]; omega,
       ⟨by rw [hr15']; exact hrax, hr14', hrbp', hr13'⟩, by rw [hsp] at hm'; exact hm'⟩)
      (chunk000_eventually' (g20_seg s _ hm0))) ?_
  rintro d2 s2 p2 ⟨hq15, hq14, hqbp, hq13⟩ ⟨-, sbp, -, s13, s14, s15⟩ hrsp2 hdf2 hrax2 hp20 hp216 hp2 hm2 htt2
  -- call 3 (ptn)
  refine zcall 4 n (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ W))
    (fun d => d.regs.r15.toBitVec = BitVec.ofNat 64 p1 ∧
      d.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧ d.regs.r14 = s.regs.r14 ∧
      d.regs.rbp = s.regs.rbp ∧ d.regs.r13 = s.regs.r13) hal (by omega) htt2 c0_z26 (by
    rw [sparseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', hrdi, hrbx', hr14', hrbp', hr13', _, hr15', hm'⟩ =>
      ⟨hpc, by rw [hrsp, hrsp2], by rw [hdf', hdf2],
       by rw [hrdi, ← UInt64.toNat_toBitVec, s14, hq14, hr14, BitVec.toNat_ofNat]; omega,
       ⟨by rw [hr15', s15]; exact hq15, by rw [hrbx']; exact hrax2, by rw [hr14', s14, hq14],
        by rw [hrbp', sbp, hqbp], by rw [hr13', s13, hq13]⟩, by rw [hrsp2] at hm'; exact hm'⟩)
      (chunk000_eventually' (g23_seg s2 (Reserve 24 (sp - 8) ⋆ (Heap ⋆
        (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ W)))) (by rw [hrsp2]; exact hm2)))) ?_
  rintro d3 s3 p3 ⟨hq15, hqbx, hq14, hqbp, hq13⟩ ⟨sbx, sbp, -, s13, s14, s15⟩ hrsp3 hdf3 hrax3 hp30 - hp3 hm3 htt3
  -- call 4 (orbits)
  refine zcall 4 n (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ W)))
    (fun d => d.regs.r14.toBitVec = BitVec.ofNat 64 p1 ∧ d.regs.r15.toBitVec = BitVec.ofNat 64 p1 ∧
      d.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧ d.regs.r12.toBitVec = BitVec.ofNat 64 p3 ∧
      d.regs.rbp = s.regs.rbp ∧ d.regs.r13 = s.regs.r13) hal (by omega) htt3 c0_z30 (by
    rw [sparseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', hrdi, hr14', hr12', hrbp', hr13', hrbx', hr15', hm'⟩ =>
      ⟨hpc, by rw [hrsp, hrsp3], by rw [hdf', hdf3],
       by rw [hrdi, ← UInt64.toNat_toBitVec, s14, hq14, hr14, BitVec.toNat_ofNat]; omega,
       ⟨by rw [hr14', s15]; exact hq15, by rw [hr15', s15]; exact hq15,
        by rw [hrbx', sbx]; exact hqbx, by rw [hr12']; exact hrax3,
        by rw [hrbp', sbp, hqbp], by rw [hr13', s13, hq13]⟩, by rw [hrsp3] at hm'; exact hm'⟩)
      (chunk000_eventually' (g26_seg s3 (Reserve 24 (sp - 8) ⋆ (Heap ⋆
        (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆ W))))) (by rw [hrsp3]; exact hm3)))) ?_
  rintro d4 s4 p4 ⟨hq14, hq15, hqbx, hq12, hqbp, hq13⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hrsp4 hdf4 hrax4 hp40 - hp4 hm4 htt4
  -- the glue to the colour loop
  subst hW
  have hm4' : s4.dmem =⋆ Owned 4 (s4.regs.rsp.toBitVec + 28) ⋆ (Owned 8 (s4.regs.rsp.toBitVec + 32) ⋆
      (Owned 8 (s4.regs.rsp.toBitVec + 56) ⋆ (Owned 8 (s4.regs.rsp.toBitVec + 8) ⋆
      W1 n sp xs t0 ra R out0 os I p1 p2 p3 p4))) := by
    rw [hrsp4]; unfold W0 at hm4; unfold W1 Arr4; ecancel
  refine lift_tt (by
    rw [sparseImage_exe]
    exact chunk000_eventually' (g30_seg s4 n p1 p4 _ hn0 hn hp1 (by omega) hrax4
      (by rw [s13, hq13]; exact hr13) (by rw [s15]; exact hq15) hm4')) htt4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hrsp5, hdf5, hrbx5, hrbp5, hr125, hr135, hr145, hr155, hm5⟩ htt5
  simp only at hpc5 hrsp5 hdf5 hrbx5 hrbp5 hr125 hr135 hr145 hr155 hm5 htt5 ⊢
  subst hpc5
  refine hk os s5 ⟨p1, p2, p3, p4, I, ⟨hp10, hp1, hp20, hp2, hp30, hp3, hp40, hp4⟩, hp216,
    by rw [hrsp5, hrsp4], by rw [hdf5, hdf4],
    by rw [hr145, s14]; exact hq14, by rw [hr155, s15]; exact hq15,
    by rw [hrbp5, sbp, hqbp]; exact hrbp, by rw [hrbx5, sbx]; exact hqbx,
    by rw [hr125, s12]; exact hq12, by rw [hr135, s13, hq13]; exact hr13, hout, hll, ?_⟩ htt5
  rw [hrsp4] at hm5
  unfold W1 at hm5
  unfold Fr1 Low
  rw [reserve_cut _ 24 _ (by omega) (by omega)]
  ecancel

end Z

end Track4.Sp.Fn.Harness.Main
