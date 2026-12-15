import Track4.Fn.Harness.MainH

/-!
# `main` (chunk 0): the edge loop (`0x401158`..`0x4011b7`)

* `body95` (idx 95..116): one edge's body (`MainH`'s `b95_seg`..`b115_seg` composed).
* `rdcall_ri`: `rdcall` also carrying `RomInv` of `main`'s bit table (`0x40d080`).
* `edge_loop`: the loop at `L401158` (`addrOf 90`), by induction on the edges left; exits to
  `addrOf 117` with `edgeWords M es ne`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit
open NautyVerified.Spec (bitAt)

theorem setEdge_or (M : Nat) (W : Nat → BitVec 64) (x y : Nat) :
    (fun w => if w = M * x + y / 64 then W (M * x + y / 64) ||| bitAt (y % 64) else W w) =
      setEdge M W x y := by
  funext w; simp only [setEdge]; split <;> simp_all

section Body
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
/-- idx 95..116: one edge's two `ADDONEEDGE` halves and the loop test. -/
theorem body95 (s : MachineData) (x y M ne k N : Nat) (g : BitVec 64) (W : Nat → BitVec 64)
    (R : Mem 64 → Prop) (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) (hM : M < 2 ^ 16) (hne : ne < 2 ^ 31)
    (hk : k ≤ ne) (hi1 : M * x + y / 64 < N) (hi2 : M * y + x / 64 < N)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 x) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 y)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 M) (hr13 : s.regs.r13.toBitVec = g)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 ne) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 k)
    (hbit : RomCells 8 mainBitA bitU 64 s.rom) (habs : Absent mainBitA 512 s.dmem)
    (hm : s.dmem =⋆ CellsAt 8 g (words W) N ⋆ R) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if k = ne then chunk000.toExecutable.addrOf 117 else
          chunk000.toExecutable.addrOf 90) ∧ st.data.df = s.df ∧ st.data.rom = s.rom ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ CellsAt 8 g (words (setEdge M (setEdge M W x y) y x)) N ⋆ R) ∧
        Absent mainBitA 512 st.data.dmem)
      ⟨s, chunk000.toExecutable.addrOf 95⟩ := by
  refine eventually_trans _ _ _ _ (b95_seg s x y M hx hy hM hr14 hrax hr12) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, ⟨d1, f1, o1, p1, b1, q1, m1, n1, t1, u1⟩, hax1, hcx1, hdx1, hr81⟩
  simp only at hpc1 d1 f1 o1 p1 b1 q1 m1 n1 t1 u1 hax1 hcx1 hdx1 hr81
  subst hpc1
  refine eventually_trans _ _ _ _ (b101_seg s1 (x % 64) (by omega) (by rw [o1]; exact hbit)
    (by rw [d1]; exact habs) hdx1) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, ⟨d2, f2, o2, p2, b2, q2, m2, n2, t2, u2⟩, hax2, hcx2, hdx2, hr82⟩
  simp only at hpc2 d2 f2 o2 p2 b2 q2 m2 n2 t2 u2 hax2 hcx2 hdx2 hr82
  subst hpc2
  refine eventually_trans _ _ _ _ (b102_seg s2 x y M hx hy hM (by rw [hcx2, hcx1])
    (by rw [hax2, hax1, hrax]) (by rw [hr82, hr81]) (by rw [m2, m1, hr12])) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, ⟨d3, f3, o3, p3, b3, q3, m3, n3, t3, u3⟩, hax3, hcx3, hdx3, hr83⟩
  simp only at hpc3 d3 f3 o3 p3 b3 q3 m3 n3 t3 u3 hax3 hcx3 hdx3 hr83
  subst hpc3
  refine eventually_trans _ _ _ _ (b108_seg s3 (y % 64) (by omega) (by rw [o3, o2, o1]; exact hbit)
    (by rw [d3, d2, d1]; exact habs) hr83) ?_
  rintro ⟨s4, pc4⟩ ⟨hpc4, ⟨d4, f4, o4, p4, b4, q4, m4, n4, t4, u4⟩, hax4, hcx4, hdx4, hr84⟩
  simp only at hpc4 d4 f4 o4 p4 b4 q4 m4 n4 t4 u4 hax4 hcx4 hdx4 hr84
  subst hpc4
  refine eventually_trans _ _ _ _ (b109_seg s4 g (bitAt (y % 64)) W N (M * x + y / 64) R hi1
    (by rw [d4, d3, d2, d1]; exact hm) (by rw [n4, n3, n2, n1]; exact hr13) (by rw [hcx4, hcx3])
    hr84) ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hr5, hdf5, hro5, hm5, ha5⟩
  simp only at hpc5 hr5 hdf5 hro5 hm5 ha5
  subst hpc5
  rw [setEdge_or] at hm5
  refine eventually_trans _ _ _ _ (b110_seg s5 x y M hx hy hM
    (by rw [hr5, t4, t3, t2, t1]; exact hr14) (by rw [hr5, hax4, hax3])) ?_
  rintro ⟨s6, pc6⟩ ⟨hpc6, ⟨d6, f6, o6, p6, b6, q6, m6, n6, t6, u6⟩, hax6, hdx6⟩
  simp only at hpc6 d6 f6 o6 p6 b6 q6 m6 n6 t6 u6 hax6 hdx6
  subst hpc6
  refine eventually_trans _ _ _ _ (b114_seg s6 g (bitAt (x % 64)) (setEdge M W x y) N
    (M * y + x / 64) R hi2 (by rw [d6]; exact hm5) (by rw [n6, hr5, n4, n3, n2, n1]; exact hr13)
    hax6 (by rw [hdx6, hr5, hdx4, hdx3, hdx2])) ?_
  rintro ⟨s7, pc7⟩ ⟨hpc7, hr7, hdf7, hro7, hm7, ha7⟩
  simp only at hpc7 hr7 hdf7 hro7 hm7 ha7
  subst hpc7
  rw [setEdge_or] at hm7
  refine eventually_weaken _ _ _ _ ?_ (b115_seg s7 ne k hne hk
    (by rw [hr7, b6, hr5, b4, b3, b2, b1]; exact hrbx)
    (by rw [hr7, q6, hr5, q4, q3, q2, q1]; exact hrbp))
  rintro ⟨s8, pc8⟩ ⟨hpc8, hr8, hdf8, hd8, hro8⟩
  simp only at hpc8 hr8 hdf8 hd8 hro8 ⊢
  refine ⟨hpc8, by rw [hdf8, hdf7, f6, hdf5, f4, f3, f2, f1],
    by rw [hro8, hro7, o6, hro5, o4, o3, o2, o1],
    by rw [hr8, hr7, p6, hr5, p4, p3, p2, p1], by rw [hr8, hr7, b6, hr5, b4, b3, b2, b1],
    by rw [hr8, hr7, q6, hr5, q4, q3, q2, q1], by rw [hr8, hr7, m6, hr5, m4, m3, m2, m1],
    by rw [hr8, hr7, n6, hr5, n4, n3, n2, n1], by rw [hr8, hr7, t6, hr5, t4, t3, t2, t1],
    by rw [hr8, hr7, u6, hr5, u4, u3, u2, u1], by rw [hd8]; exact hm7, ?_⟩
  rw [hd8]
  exact ha7 _ _ (by rw [d6]; exact ha5 _ _ (by rw [d4, d3, d2, d1]; exact habs))

end Body

/-- `rdcall`, also carrying `RomInv` of `main`'s bit table into the continuation. -/
theorem rdcall_ri {P : Proc → Prop} {os : OS} {init : MachineState} {ret target : Int64}
    {S : BitVec 64} (x : Int) (xs : List Int) (I : List UInt8) (F : Mem 64 → Prop)
    (Q : MachineData → Prop) (hS : S.toNat % 16 = 0) (ht : TT init.data)
    (hri : RomInv denseImage.romMem mainBitA 512 init.data)
    (htgt : target = Int64.ofInt 0x40a680) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hll : LinesLeft (x :: xs) I)
    (hseg : Eventually (step1 denseImage.exe) (fun st => st.pc = target ∧
      st.data.regs.rsp.toBitVec = S - 8 ∧ st.data.df = false ∧ Q st.data ∧
      (st.data.dmem =⋆ RetCell ret (S - 8) ⋆ (InState os.stdin I ⋆ F))) init)
    (hk : ∀ d s (os' : OS) (I' : List UInt8), Q d → SavedRegs d s → s.regs.rsp.toBitVec = S →
      s.df = false → s.regs.rax.toBitVec = BitVec.ofInt 64 x → os'.out = os.out →
      LinesLeft xs I' → (s.dmem =⋆ Owned 8 (S - 8) ⋆ (InState os'.stdin I' ⋆ F)) → TT s →
      RomInv denseImage.romMem mainBitA 512 s →
      Eventually (Proc.step denseImage) P ⟨⟨s, ret⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨init, os, none⟩ := by
  refine carry_ri dense_mainBit_inRom (Q := fun σ => ∃ d s os' I', σ = ⟨⟨s, ret⟩, os', none⟩ ∧
      Q d ∧ SavedRegs d s ∧ s.regs.rsp.toBitVec = S ∧ s.df = false ∧
      s.regs.rax.toBitVec = BitVec.ofInt 64 x ∧ os'.out = os.out ∧ LinesLeft xs I' ∧
      (s.dmem =⋆ Owned 8 (S - 8) ⋆ (InState os'.stdin I' ⋆ F)) ∧ TT s)
    (rdcall x xs I F Q hS ht htgt hx1 hx2 hll hseg
      (fun d s os' I' h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
        .done _ ⟨d, s, os', I', rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)) hri ?_
  rintro σ ⟨d, s, os', I', rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hri'
  exact hk d s os' I' h1 h2 h3 h4 h5 h6 h7 h8 h9 hri'

theorem edge_idx {n M x y : Nat} (hx : x < n) (hy : y < n) (hnM : n ≤ 64 * M) :
    M * x + y / 64 < M * n := by
  have h1 : M * (x + 1) ≤ M * n := Nat.mul_le_mul_left M hx
  rw [Nat.mul_succ] at h1
  omega

/-- The pair list the edge loop reads. -/
def edgeIns {n : Nat} (es : List (Fin n × Fin n)) : List Int :=
  es.flatMap fun e => [(e.1.val : Int), (e.2.val : Int)]

section Loop
attribute [local instance] chunk000_layout

set_option maxHeartbeats 8000000 in
/-- **The edge loop** (`0x401158`..`0x4011b7`), from edge `k < ne`: reads the remaining edges and
sets both halves of each in the graph; exits to `addrOf 117` with `edgeWords M es ne`. -/
theorem edge_loop {n : Nat} (es : List (Fin n × Fin n)) (M N p5 : Nat) (sp : BitVec 64)
    (F : Mem 64 → Prop) (v15 : UInt64) (out0 : List (Nat × List UInt8))
    (hn : n ≤ 65536) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 16) (hN : N = M * n)
    (hne : es.length < 2 ^ 31) (hal : sp.toNat % 16 = 0) {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData) (I' : List UInt8), s'.regs.rsp.toBitVec = sp →
      s'.df = false → s'.regs.rbx.toBitVec = BitVec.ofNat 64 es.length →
      s'.regs.rbp.toBitVec = BitVec.ofNat 64 es.length →
      s'.regs.r12.toBitVec = BitVec.ofNat 64 M → s'.regs.r13.toBitVec = BitVec.ofNat 64 p5 →
      s'.regs.r15 = v15 → os'.out = out0 → LinesLeft [] I' →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os'.stdin I' ⋆
        (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es es.length)) N ⋆ F))) → TT s' →
      RomInv denseImage.romMem mainBitA 512 s' →
      Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 117⟩, os', none⟩) :
    ∀ (j k : Nat) (os : OS) (s : MachineData) (I : List UInt8), es.length - k = j →
      k < es.length → os.out = out0 → s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rbx.toBitVec = BitVec.ofNat 64 es.length → s.regs.rbp.toBitVec = BitVec.ofNat 64 k →
      s.regs.r12.toBitVec = BitVec.ofNat 64 M → s.regs.r13.toBitVec = BitVec.ofNat 64 p5 →
      s.regs.r15 = v15 → LinesLeft (edgeIns (es.drop k)) I →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
        (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es k)) N ⋆ F))) → TT s →
      RomInv denseImage.romMem mainBitA 512 s →
      Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 90⟩, os, none⟩ := by
  intro j
  induction j with
  | zero => intro k _ _ _ hj hk; omega
  | succ j ih =>
  intro k os s I hj hk' hout hsp hdf hbx hbp h12 h13 h15 hll hm htt hri
  rw [edgeIns, List.drop_eq_getElem_cons hk', List.flatMap_cons, List.cons_append,
    List.cons_append, List.nil_append] at hll
  have hx := es[k].1.isLt
  have hy := es[k].2.isLt
  refine rdcall_ri (ret := chunk000.toExecutable.addrOf 92) (es[k].1.val : Int) _ I
    (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es k)) N ⋆ F)
    (fun d => d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15)
    hal htt hri c0_read92 (by omega) (by omega) hll ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    refine eventually_weaken _ _ _ _ ?_ (c90_seg s _ (by rw [hsp]; exact hm))
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hbx1, hbp1, h121, h131, h141, h151, hm1⟩
    simp only at hpc1 hsp1 hdf1 hbx1 hbp1 h121 h131 h141 h151 hm1 ⊢
    rw [hsp] at hsp1 hm1
    exact ⟨hpc1, hsp1, by rw [hdf1, hdf], ⟨hbx1, hbp1, h121, h131, h141, h151⟩, hm1⟩
  rintro d1 s1 os1 I1 ⟨q1, q2, q3, q4, q5, q6⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hsp1 hdf1 hrax1
    hout1 hll1 hm1 htt1 hri1
  refine rdcall_ri (ret := chunk000.toExecutable.addrOf 95) (es[k].2.val : Int) _ I1
    (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es k)) N ⋆ F)
    (fun d => d.regs.rbx = s1.regs.rbx ∧ d.regs.rbp.toBitVec = BitVec.ofNat 64 (k + 1) ∧
      d.regs.r12 = s1.regs.r12 ∧ d.regs.r13 = s1.regs.r13 ∧ d.regs.r14 = s1.regs.rax ∧
      d.regs.r15 = s1.regs.r15)
    hal htt1 hri1 c0_read95 (by omega) (by omega) hll1 ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    refine eventually_weaken _ _ _ _ ?_ (c92_seg s1 k (by omega) _
      (by rw [sbp, q2, hbp]) (by rw [hsp1]; exact hm1))
    rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hbx2, hbp2, h122, h132, h142, h152, hm2⟩
    simp only at hpc2 hsp2 hdf2 hbx2 hbp2 h122 h132 h142 h152 hm2 ⊢
    rw [hsp1] at hsp2 hm2
    exact ⟨hpc2, hsp2, by rw [hdf2, hdf1], ⟨hbx2, hbp2, h122, h132, h142, h152⟩, hm2⟩
  rintro d2 s2 os2 I2 ⟨r1, r2, r3, r4, r5, r6⟩ ⟨tbx, tbp, t12, t13, t14, t15⟩ hsp2 hdf2 hrax2
    hout2 hll2 hm2 htt2 hri2
  have hm2' : s2.dmem =⋆ CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es k)) N ⋆
      (Owned 8 (sp - 8) ⋆ (InState os2.stdin I2 ⋆ F)) := by clear hm1 hm; ecancel
  have hb := chunk000_eventually' (body95 s2 es[k].1.val es[k].2.val M es.length (k + 1) N (BitVec.ofNat 64 p5)
      (edgeWords M es k) _ (by omega) (by omega) hM hne (by omega)
      (by rw [hN]; exact edge_idx hx hy hnM) (by rw [hN]; exact edge_idx hy hx hnM)
      (by rw [t14, r5, hrax1, BitVec.ofInt_natCast])
      (by rw [hrax2, BitVec.ofInt_natCast])
      (by rw [t12, r3, s12, q3, h12]) (by rw [t13, r4, s13, q4, h13])
      (by rw [tbx, r1, sbx, q1, hbx]) (by rw [tbp, r2])
      (by rw [hri2.1]; exact dense_mainBit) hri2.2 hm2')
  rw [← denseImage_exe] at hb
  refine lift_tt_ri hb htt2 hri2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hdf3, hro3, hsp3, hbx3, hbp3, h123, h133, h143, h153, hm3, ha3⟩ htt3 hri3
  simp only at hpc3 hdf3 hro3 hsp3 hbx3 hbp3 h123 h133 h143 h153 hm3 ha3 htt3 hri3
  rw [← edgeWords_succ M es hk'] at hm3
  have hm3' : s3.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os2.stdin I2 ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es (k + 1))) N ⋆ F)) := by
    clear hm2' hm2 hm1 hm; ecancel
  have e15 : s3.regs.r15 = v15 := by rw [h153, t15, r6, s15, q6, h15]
  have e12 : s3.regs.r12.toBitVec = BitVec.ofNat 64 M := by rw [h123, t12, r3, s12, q3, h12]
  have e13 : s3.regs.r13.toBitVec = BitVec.ofNat 64 p5 := by rw [h133, t13, r4, s13, q4, h13]
  have ebx : s3.regs.rbx.toBitVec = BitVec.ofNat 64 es.length := by
    rw [hbx3, tbx, r1, sbx, q1, hbx]
  have ebp : s3.regs.rbp.toBitVec = BitVec.ofNat 64 (k + 1) := by rw [hbp3, tbp, r2]
  have esp : s3.regs.rsp.toBitVec = sp := by rw [hsp3, hsp2]
  have edf : s3.df = false := by rw [hdf3, hdf2]
  have eout : os2.out = out0 := by rw [hout2, hout1, hout]
  by_cases hkn : k + 1 = es.length
  · rw [if_pos hkn] at hpc3
    subst hpc3
    rw [hkn] at hm3' ebp
    rw [hkn, List.drop_length, List.flatMap_nil] at hll2
    exact hk os2 s3 I2 esp edf ebx ebp e12 e13 e15 eout hll2 hm3' htt3 hri3
  · rw [if_neg hkn] at hpc3
    subst hpc3
    exact ih (k + 1) os2 s3 I2 (by omega) (by omega) eout esp edf ebx ebp e12 e13 e15 hll2 hm3'
      htt3 hri3

end Loop

end Track4.Fn.Harness.Main
