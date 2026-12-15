import Track4.Fn.Harness.MainO
import Track4.Fn.NvWrite
import Track4.Fn.T3NvWrite.Spec

/-!
# `main` (chunk 0): the output after `densenauty`, first part (idx 184..199)

* `wcall`: a call of `nv_write(x)` ending a step1 segment, lifted to the process.
* `w184_seg` (184..186): pop the stack arguments, `nv_write(2)`.
* `w187_seg` (187..189), `w190_seg` (190..193), `w194_seg` (194..195): the `lab` loop.
* `w196_seg` (196..197): `nv_write(3)`; `w198_seg` (198..201): the `orbits` loop's bounds.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

theorem res40' (r : BitVec 64) : Reserve 40 (r - 8) = Owned 40 (r - 48) := by
  rw [Reserve]; congr 1; bv_omega

/-- A call of `nv_write(x)` at the end of a step1 segment, in the process. -/
theorem wcall {P : Proc → Prop} {os : OS} {init : MachineState} {ret target : Int64}
    {S : BitVec 64} (x : Int) (O : List UInt8) (F : Mem 64 → Prop)
    (Q : MachineData → Prop) (hS : S.toNat % 16 = 0) (ht : TT init.data)
    (htgt : target = Int64.ofInt 0x40a7c0) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hseg : Eventually (step1 denseImage.exe) (fun st => st.pc = target ∧
      st.data.regs.rsp.toBitVec = S - 8 ∧ st.data.df = false ∧ Q st.data ∧
      st.data.regs.rdi.toBitVec = BitVec.ofInt 64 x ∧
      (st.data.dmem =⋆ RetCell ret (S - 8) ⋆ (Owned 40 (S - 48) ⋆ (OutState os.out O ⋆ F)))) init)
    (hk : ∀ d s (os' : OS), Q d → SavedRegs d s → s.regs.rsp.toBitVec = S →
      s.df = false → os'.stdin = os.stdin →
      (s.dmem =⋆ Owned 8 (S - 8) ⋆ (Owned 40 (S - 48) ⋆
        (OutState os'.out (O ++ decimal x ++ [10]) ⋆ F))) → TT s →
      Eventually (Proc.step denseImage) P ⟨⟨s, ret⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨init, os, none⟩ := by
  refine lift_tt hseg ht ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf, hq, hdi, hm⟩ htt
  simp only at hpc hrsp hdf hq hdi hm htt ⊢
  subst hpc
  rw [htgt]
  refine ProcSpec.call (ProcSpec.tt (Track3.NvWrite.t3_nv_write_spec x O F ret))
    ⟨⟨⟨?_, hdf, ?_⟩, htt.1.romOk, hdi, hx1, hx2⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  · rw [hrsp, res40']; exact hm
  rintro os' s ⟨⟨hst, ⟨hrsp', hdf', hsav, hm'⟩, -, -⟩, htt'⟩
  rw [hrsp, res40'] at hm'
  exact hk d s os' hq hsav (by rw [hrsp', hrsp]; bv_omega) hdf' hst hm' htt'


theorem cadd (k a i : Nat) (h : a + k * i < 2 ^ 64) :
    cellAddr k (BitVec.ofNat 64 a) i = BitVec.ofNat 64 (a + k * i) := by
  unfold cellAddr; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

section SegP
attribute [local instance] chunk000_layout


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 184..186: `add $0x20,%rsp; mov $2,%edi; call nv_write`. -/
theorem w184_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 24) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 187 + 38156 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 2 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 187) (s.regs.rsp.toBitVec + 24) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 184⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR]; bv_omega)
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R + 24 := by simp (config := { zetaDelta := true }) [hR]; bv_omega
  clear_value vs2
  subst hvs2
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 187..189: `mov 0x18(%rsp),%rax` (`4 n`); `lea (%rbx,%rax,1),%rbp`; to `L4012c0`. -/
theorem w187_seg (s : MachineData) (a n : Nat) (X : Mem 64 → Prop) (ha : a + 4 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 a)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 24) ((4 * n : Nat) : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 190 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n))
      ⟨s, chunk000.toExecutable.addrOf 187⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 ((4 * n : Nat) : Int)).At (R + 24)) ⋆ X := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
    hbx, BitVec.setWidth_eq, BitVec.ofNat_toNat, toInt64_ofNat (by omega : 4 * n < 2 ^ 63), Int.mul_one,
    BitVec.ofInt_natCast, show Int64.toInt 0 = 0 from by decide]
  first
    | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 190..193: `L4012c0: movslq (%rbx),%rdi; add $4,%rbx; call nv_write`: `lab[i]`. -/
theorem w190_seg (s : MachineData) (a n i : Nat) (vs : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (ha : a + 4 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * i))
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 194 + 38132 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 (vs i)) ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) ∧
        st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 194) (s.regs.rsp.toBitVec - 8) ⋆
          (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 190⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨F1, hF1⟩ := CellsAt.load hm hi
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    kaddr
    simp only [hbx]
    first
      | exact cadd 4 a i (by omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vbx _ vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  have hvbx : vbx = BitVec.ofNat 64 (a + 4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [hbx]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    first | omega | (simp; omega)
  clear_value vs2 vbx
  subst hvs2 hvbx
  have hF2 : s.dmem =⋆ Eq (b0.At (R - 8)) ⋆ (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ X) :=
    hF0
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF2, hb0⟩ _⟩




set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 194..195: `cmp %rbx,%rbp; jne L4012c0`. -/
theorem w194_seg (s : MachineData) (a n i : Nat) (hi : i < n) (ha : a + 4 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)))
    (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n then chunk000.toExecutable.addrOf 196 else
          chunk000.toExecutable.addrOf 190) ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem)
      ⟨s, chunk000.toExecutable.addrOf 194⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hbx, hbp]
    first
      | (rw [cond_z64]
         apply decide_eq_decide.mpr
         constructor
         · intro h; have := congrArg BitVec.toNat h; simp at this; omega
         · intro h; congr 1; omega)
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hvn : i + 1 = n
  · simp only [hzf, hvn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hzf, hvn, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl⟩


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 196..197: `mov $3,%edi; call nv_write`. -/
theorem w196_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 198 + 38117 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 3 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 198) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 196⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value vs2
  subst hvs2
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 198..202: `mov 0x8(%rsp),%rbx` (`orbits`); `mov 0x18(%rsp),%rbp` (`4 n`);
`add %rbx,%rbp`; to `L4012f0`. -/
theorem w198_seg (s : MachineData) (a n : Nat) (X : Mem 64 → Prop) (ha : a + 4 * n < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 8) (a : Int) ⋆
      (cell 8 (s.regs.rsp.toBitVec + 24) ((4 * n : Nat) : Int) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 202 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 a ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n))
      ⟨s, chunk000.toExecutable.addrOf 198⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (a : Int)).At (R + 8)) ⋆
      (Eq ((Int.toBytes 8 ((4 * n : Nat) : Int)).At (R + 24)) ⋆ X) := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at (sep_swap hl) (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
    Nat.shiftRight_zero]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

end SegP
end Track4.Fn.Harness.Main
