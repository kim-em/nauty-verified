import Track4.Sp.Fn.Harness.MainK

/-!
# The sparse `main` (chunk 0): the `lab`/`ptn` listing (idx 101..126)

Ported from the dense `Fn/Harness/MainL.lean` (registers renamed as in `MainK`).

* `lab_inner`: the pass over the vertices for one colour (induction on `n - v`).
* `lab_outer`: the passes for colours `c..K-1` (induction on `K - c`).
* `lab_all`: from `L4011b8` (`addrOf 101`) with zeroed `lab`/`ptn` to `addrOf 126` with
  `labAfter key n (mx + 1) 0` and `ptnAfter key n (mx + 1) 0`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Fn.Harness.MainPure
open Track4.Fn.Harness.MainDefs (listed labAfter ptnAfter)

section LoopL
attribute [local instance] chunk000_layout

set_option maxHeartbeats 8000000 in
/-- The inner `lab` loop (`L4011eb`) for colour `c`, from vertex `v`. -/
theorem lab_inner (key : Nat → Nat) (p1 p2 p3 n c : Nat) (vsp vbp v12 : UInt64)
    (X : Mem 64 → Prop) (hn : n ≤ 65536) (hc : c < 2 ^ 31) (hkey : ∀ v < n, key v < 2 ^ 31) :
    ∀ (j v : Nat) (s : MachineData), n - v = j → v < n →
      s.regs.rsp = vsp → s.df = false → s.regs.r14 = vbp → s.regs.rbp = v12 →
      s.regs.rax.toBitVec = BitVec.ofNat 64 v → s.regs.rcx.toBitVec = BitVec.ofNat 64 c →
      s.regs.rdi.toBitVec = BitVec.ofNat 64 (listed key n c v).length →
      s.regs.r15.toBitVec = BitVec.ofNat 64 p1 → s.regs.rbx.toBitVec = BitVec.ofNat 64 p2 →
      s.regs.r12.toBitVec = BitVec.ofNat 64 p3 → s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) →
      (s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p2) (labAfter key n c v) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p3) (ptnAfter key n c v) n ⋆ X))) →
      Eventually (step1 chunk000.toExecutable)
        (fun st => st.pc = chunk000.toExecutable.addrOf 123 ∧ st.data.regs.rsp = vsp ∧
          st.data.df = false ∧ st.data.regs.r14 = vbp ∧ st.data.regs.rbp = v12 ∧
          st.data.regs.rcx.toBitVec = BitVec.ofNat 64 c ∧
          st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (listed key n c n).length ∧
          st.data.regs.r15.toBitVec = BitVec.ofNat 64 p1 ∧
          st.data.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧
          st.data.regs.r12.toBitVec = BitVec.ofNat 64 p3 ∧
          st.data.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) ∧
          (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
            (CellsAt 4 (BitVec.ofNat 64 p2) (labAfter key n c n) n ⋆
            (CellsAt 4 (BitVec.ofNat 64 p3) (ptnAfter key n c n) n ⋆ X))))
        ⟨s, chunk000.toExecutable.addrOf 112⟩ := by
  intro j
  induction j with
  | zero => intro v s hj hv; omega
  | succ j ih =>
  intro v s hj hv hsp hdf hbp h12 hax hsi hdi h14 hbx h13 h15 hm
  have hle := length_listed_le key (c := c) (by omega : v + 1 ≤ n)
  have hsucc := listed_succ key n c v
  have hlen : key v = c → (listed key n c v).length < n := by
    intro h; rw [hsucc, if_pos h, List.length_append] at hle; simp at hle; omega
  refine eventually_trans _ _ _ _ (l112_seg s p1 p2 p3 n v c (listed key n c v).length (key v)
    (fun v => (key v : Int)) _ _ X hv hn hc (hkey v hv) hlen
    (by have := length_listed_le key (n := n) (c := c) (j := v) (by omega); omega) rfl hax hsi hdi h14 hbx
    h13 hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hax1, hsi1, hdi1, h121, hbx1, hbp1, h131, h141, h151, hm1⟩
  simp only at hpc1 hsp1 hdf1 hax1 hsi1 hdi1 h121 hbx1 hbp1 h131 h141 h151 hm1
  subst hpc1
  have hdi1' : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (listed key n c (v + 1)).length := by
    rw [hdi1, hsucc]; by_cases h : key v = c <;> simp [h]
  have hm1' : s1.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (labAfter key n c (v + 1)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (ptnAfter key n c (v + 1)) n ⋆ X)) := by
    by_cases h : key v = c
    · rw [if_pos h, if_pos h, labAfter_succ key h, ptnAfter_succ key h] at hm1; exact hm1
    · rw [if_neg h, if_neg h, ← labAfter_skip key h, ← ptnAfter_skip key h] at hm1; exact hm1
  refine eventually_trans _ _ _ _ (l119_seg s1 n v hv hn (by rw [hax1, hax]) (by rw [h151, h15])) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hd2, hax2, hsi2, hdi2, h122, hbx2, hbp2, h132, h142, h152⟩
  simp only at hpc2 hsp2 hdf2 hd2 hax2 hsi2 hdi2 h122 hbx2 hbp2 h132 h142 h152
  rw [← hd2] at hm1'
  by_cases hvn : v + 1 = n
  · rw [if_pos hvn] at hpc2
    subst hpc2
    rw [hvn] at hdi1' hm1'
    exact .done _ ⟨rfl, by rw [hsp2, hsp1, hsp], by rw [hdf2, hdf1, hdf], by rw [hbp2, hbp1, hbp],
      by rw [h122, h121, h12], by rw [hsi2, hsi1, hsi], by rw [hdi2]; exact hdi1',
      by rw [h142, h141, h14], by rw [hbx2, hbx1, hbx], by rw [h132, h131, h13],
      by rw [h152, h151, h15], hm1'⟩
  · rw [if_neg hvn] at hpc2
    subst hpc2
    exact ih (v + 1) s2 (by omega) (by omega) (by rw [hsp2, hsp1, hsp]) (by rw [hdf2, hdf1, hdf])
      (by rw [hbp2, hbp1, hbp]) (by rw [h122, h121, h12]) (hax2 (by omega))
      (by rw [hsi2, hsi1, hsi]) (by rw [hdi2]; exact hdi1') (by rw [h142, h141, h14])
      (by rw [hbx2, hbx1, hbx]) (by rw [h132, h131, h13]) (by rw [h152, h151, h15]) hm1'


set_option maxHeartbeats 8000000 in
/-- The outer `lab` loop (`L4011e0`), from colour `c < K`. -/
theorem lab_outer (key : Nat → Nat) (p1 p2 p3 n K : Nat) (vsp vbp v12 : UInt64)
    (X : Mem 64 → Prop) (hn0 : 0 < n) (hn : n ≤ 65536) (hK : K < 2 ^ 31)
    (hkey : ∀ v < n, key v < 2 ^ 31) (h12 : v12.toBitVec = BitVec.ofNat 64 K) :
    ∀ (j c : Nat) (s : MachineData), K - c = j → c < K →
      s.regs.rsp = vsp → s.df = false → s.regs.r14 = vbp → s.regs.rbp = v12 →
      s.regs.rcx.toBitVec = BitVec.ofNat 64 c →
      s.regs.rdi.toBitVec = BitVec.ofNat 64 (listed key n c 0).length →
      s.regs.r15.toBitVec = BitVec.ofNat 64 p1 → s.regs.rbx.toBitVec = BitVec.ofNat 64 p2 →
      s.regs.r12.toBitVec = BitVec.ofNat 64 p3 → s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) →
      (s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p2) (labAfter key n c 0) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p3) (ptnAfter key n c 0) n ⋆ X))) →
      Eventually (step1 chunk000.toExecutable)
        (fun st => st.pc = chunk000.toExecutable.addrOf 126 ∧ st.data.regs.rsp = vsp ∧
          st.data.df = false ∧ st.data.regs.r14 = vbp ∧
          st.data.regs.r15.toBitVec = BitVec.ofNat 64 p1 ∧
          st.data.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧
          st.data.regs.r12.toBitVec = BitVec.ofNat 64 p3 ∧
          st.data.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) ∧
          (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
            (CellsAt 4 (BitVec.ofNat 64 p2) (labAfter key n K 0) n ⋆
            (CellsAt 4 (BitVec.ofNat 64 p3) (ptnAfter key n K 0) n ⋆ X))))
        ⟨s, chunk000.toExecutable.addrOf 106⟩ := by
  intro j
  induction j with
  | zero => intro c s hj hc; omega
  | succ j ih =>
  intro c s hj hc hsp hdf hbp h12' hsi hdi h14 hbx h13 h15 hm
  refine eventually_trans _ _ _ _ (l106_seg s) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hd1, hax1, hdi1, hsi1, h121, hbx1, hbp1, h131, h141, h151⟩
  simp only at hpc1 hsp1 hdf1 hd1 hax1 hdi1 hsi1 h121 hbx1 hbp1 h131 h141 h151
  subst hpc1
  have hlz : listed key n c 0 = listed key n c 0 := rfl
  refine eventually_trans _ _ _ _ (lab_inner key p1 p2 p3 n c vsp vbp v12 X hn (by omega) hkey
    n 0 s1 (by omega) hn0 (by rw [hsp1, hsp]) (by rw [hdf1, hdf]) (by rw [hbp1, hbp])
    (by rw [h121, h12']) (by rw [hax1]) (by rw [hsi1, hsi]) (by rw [hdi1, hdi])
    (by rw [h141, h14]) (by rw [hbx1, hbx]) (by rw [h131, h13]) (by rw [h151, h15])
    (by rw [hd1]; exact hm)) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hbp2, h122, hsi2, hdi2, h142, hbx2, h132, h152, hm2⟩
  simp only at hpc2 hsp2 hdf2 hbp2 h122 hsi2 hdi2 h142 hbx2 h132 h152 hm2
  subst hpc2
  rw [labAfter_next, ptnAfter_next] at hm2
  rw [listed_next] at hdi2
  refine eventually_trans _ _ _ _ (l123_seg s2 c K (by omega) hK hsi2 (by rw [h122, h12])) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, hd3, hsi3, hdi3, h123, hbx3, hbp3, h133, h143, h153⟩
  simp only at hpc3 hsp3 hdf3 hd3 hsi3 hdi3 h123 hbx3 hbp3 h133 h143 h153
  rw [← hd3] at hm2
  by_cases hcK : c + 1 = K
  · rw [if_pos hcK] at hpc3
    subst hpc3
    rw [hcK] at hm2
    exact .done _ ⟨rfl, by rw [hsp3, hsp2], by rw [hdf3, hdf2], by rw [hbp3, hbp2],
      by rw [h143, h142], by rw [hbx3, hbx2], by rw [h133, h132], by rw [h153, h152], hm2⟩
  · rw [if_neg hcK] at hpc3
    subst hpc3
    exact ih (c + 1) s3 (by omega) (by omega) (by rw [hsp3, hsp2]) (by rw [hdf3, hdf2])
      (by rw [hbp3, hbp2]) (by rw [h123, h122]) hsi3 (by rw [hdi3]; exact hdi2)
      (by rw [h143, h142]) (by rw [hbx3, hbx2]) (by rw [h133, h132]) (by rw [h153, h152]) hm2

set_option maxHeartbeats 8000000 in
/-- **The `lab`/`ptn` listing** (idx 101..125): from `L4011d0` with `lab`, `ptn` zeroed, every
colour `0..mx` in turn; ends at `addrOf 126` with `labAfter key n (mx + 1) 0`. -/
theorem lab_all (key : Nat → Nat) (p1 p2 p3 n mx : Nat) (X : Mem 64 → Prop) (s : MachineData)
    (hn0 : 0 < n) (hn : n ≤ 65536) (hmx : mx + 1 < 2 ^ 31) (hkey : ∀ v < n, key v < 2 ^ 31)
    (hdf : s.df = false) (h12 : s.regs.rbp.toBitVec = BitVec.ofNat 64 mx)
    (h14 : s.regs.r15.toBitVec = BitVec.ofNat 64 p1) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2)
    (h13 : s.regs.r12.toBitVec = BitVec.ofNat 64 p3) (h15 : s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1))
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 126 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = false ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15.toBitVec = BitVec.ofNat 64 p1 ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 p3 ∧
        st.data.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p2) (labAfter key n (mx + 1) 0) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p3) (ptnAfter key n (mx + 1) 0) n ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 101⟩ := by
  refine eventually_trans _ _ _ _ (l101_seg s mx (by omega) h12) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hd1, h121, hdi1, hsi1, hbx1, hbp1, h131, h141, h151⟩
  simp only at hpc1 hsp1 hdf1 hd1 h121 hdi1 hsi1 hbx1 hbp1 h131 h141 h151
  subst hpc1
  have hm' : s1.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (labAfter key n 0 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (ptnAfter key n 0 0) n ⋆ X)) := by
    rw [labAfter_zero, ptnAfter_zero, hd1]; exact hm
  exact lab_outer key p1 p2 p3 n (mx + 1) s.regs.rsp s.regs.r14 s1.regs.rbp X hn0 hn hmx hkey h121
    (mx + 1) 0 s1 (by omega) (by omega) hsp1 (by rw [hdf1, hdf]) hbp1 rfl (by rw [hsi1])
    (by rw [hdi1]; simp [listed]) (by rw [h141, h14]) (by rw [hbx1, hbx]) (by rw [h131, h13])
    (by rw [h151, h15]) hm'

end LoopL
end Track4.Sp.Fn.Harness.Main
